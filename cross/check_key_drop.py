"""device-testing-24: dropping a SigningKey clears both 20-byte secrets on Cortex-M models.

Builds the crate's signer for `thumbv7em-none-eabi` with debug information, finds the offsets of
`sk_seed` and `sk_prf` in `SigningKey` from that information, links the release
`<SigningKey as Drop>::drop` alone, and runs it on Unicorn's Cortex-M4 and Cortex-M7 models
against a key-sized buffer of 0xA5 bytes. The destructor must return, write zero to exactly the
40 secret bytes, and leave every other byte as it was.

Needs Python 3.11 or later, unicorn 2.1.4, LLVM's nm and objcopy, ld.lld, and the
`thumbv7em-none-eabi` target.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from unicorn import UC_ARCH_ARM, UC_HOOK_MEM_WRITE, UC_MODE_MCLASS, UC_MODE_THUMB, Uc
from unicorn import arm_const as arm

from crate_build import build_crate

TARGET = "thumbv7em-none-eabi"
CODE = 0x10000
OBJECT = 0x20000
SELF = OBJECT + 0x100
STACK = 0x40000
RETURN = 0x0FF00


def secret_offsets(ir):
    """Returns the byte offsets of `sk_seed` and `sk_prf` within `SigningKey`."""
    owners = re.findall(r'^(!\d+) = !DICompositeType\(tag: DW_TAG_structure_type, name: "SigningKey",', ir, re.M)
    if len(owners) != 1:
        raise ValueError(f"expected one SigningKey type in the debug information, found {len(owners)}")
    offsets = set()
    for name in ("sk_seed", "sk_prf"):
        found = re.findall(rf'DW_TAG_member, name: "{name}", scope: {owners[0]},[^\n]*?size: (\d+),[^\n]*?offset: (\d+)',
                           ir)
        if len(found) != 1 or int(found[0][0]) != 160 or int(found[0][1]) % 8:
            raise ValueError(f"unexpected layout of {name}: {found}")
        start = int(found[0][1]) // 8
        offsets.update(range(start, start + 20))
    if len(offsets) != 40:
        raise ValueError("the two secrets overlap")
    return offsets


def build(work):
    release = build_crate(TARGET, work, features=["sign"],
                          extra_rustc=["--emit=obj,llvm-ir", "-C", "debuginfo=2", "-C", "codegen-units=1"])
    deps = release / "deps"
    objects = sorted(deps.glob("zpq_blake2_160-*.o"), key=lambda p: p.stat().st_mtime)
    if not objects:
        raise FileNotFoundError("no object file for the crate")
    obj = objects[-1]
    offsets = secret_offsets(obj.with_suffix(".ll").read_text())
    symbols = subprocess.check_output(["llvm-nm", obj], text=True)
    drop = re.findall(r"^[0-9a-f]+ T (\S*SigningKey\S*Drop\S*4drop\S*)$", symbols, re.M)
    if len(drop) != 1:
        raise ValueError(f"expected one SigningKey destructor symbol, found {drop}")
    elf = work / "drop.elf"
    subprocess.run(["ld.lld", f"-Ttext={CODE:#x}", "--gc-sections", "--entry", drop[0], obj, "-o", elf], check=True)
    linked = subprocess.check_output(["llvm-nm", elf], text=True)
    entry = int(re.search(r"^([0-9a-f]+) T " + re.escape(drop[0]) + "$", linked, re.M)[1], 16)
    binary = work / "drop.bin"
    subprocess.run(["llvm-objcopy", "--only-section=.text", "-O", "binary", elf, binary], check=True)
    return binary.read_bytes(), entry, offsets


def run_model(model, code, entry, offsets):
    cpu = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS)
    cpu.ctl_set_cpu_model(model)
    cpu.mem_map(0, CODE + ((len(code) + 0xFFF) & ~0xFFF))
    cpu.mem_write(CODE, code)
    cpu.mem_map(OBJECT, 0x1000)
    cpu.mem_write(OBJECT, bytes([0xA5]) * 0x1000)
    cpu.mem_map(STACK - 0x1000, 0x1000)
    written, nonzero = set(), []

    def observe(cpu, access, address, size, value, data):
        if value:
            nonzero.append(address)
        written.update(range(address - SELF, address - SELF + size))

    cpu.hook_add(UC_HOOK_MEM_WRITE, observe, begin=OBJECT, end=OBJECT + 0xFFF)
    cpu.reg_write(arm.UC_ARM_REG_R0, SELF)
    cpu.reg_write(arm.UC_ARM_REG_LR, RETURN | 1)
    cpu.reg_write(arm.UC_ARM_REG_SP, STACK)
    cpu.emu_start(entry | 1, RETURN, count=10_000)
    after = bytes(cpu.mem_read(OBJECT, 0x1000))
    wanted = bytearray([0xA5]) * 0x1000
    for offset in offsets:
        wanted[SELF - OBJECT + offset] = 0
    problems = []
    if cpu.reg_read(arm.UC_ARM_REG_PC) != RETURN:
        problems.append("the destructor did not return")
    if nonzero:
        problems.append(f"nonzero writes at {[hex(a) for a in nonzero[:4]]}")
    if after != wanted:
        kept = sum(after[SELF - OBJECT + o] != 0 for o in offsets)
        changed = sum(1 for i in range(0x1000) if after[i] != wanted[i] and (i - (SELF - OBJECT)) not in offsets)
        problems.append(f"{kept} of 40 secret bytes not cleared, {changed} other bytes changed")
    return problems


def main():
    failures = []
    with tempfile.TemporaryDirectory() as directory:
        code, entry, offsets = build(Path(directory))
        for name in ("M4", "M7"):
            problems = run_model(getattr(arm, f"UC_CPU_ARM_CORTEX_{name}"), code, entry, offsets)
            print(f"Cortex-{name}: " + ("; ".join(problems) if problems else "the destructor cleared the 40 secret bytes and kept the rest"))
            failures += [f"Cortex-{name}: {p}" for p in problems]
    if failures:
        print("device-testing-24 failures:", *failures, sep="\n  ", file=sys.stderr)
        return 1
    print("device-testing-24: both models clear both secrets")
    return 0


if __name__ == "__main__":
    sys.exit(main())
