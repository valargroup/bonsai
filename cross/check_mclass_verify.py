"""device-testing-23: the public verifier on Unicorn's Cortex-M4 and Cortex-M7 models.

For each of the ten numbered vectors the verifier must accept the published signature and reject
five changes of it: one byte appended to the message, the signature one byte short and one byte
long, and the key one byte short and one byte long. Each call must return normally and use no
more stack than the device budget.

The budget is Keystone's: it signs Zcash transactions from its UI task (`src/ui/gui_chain/multi/
gui_zcash.c`), whose stack is 26 KiB (`src/tasks/ui_display_task.c`, keystone3-firmware
`cb55636a9`). The run measures two depths: the deepest stack byte the call changes, against two
fill patterns, and the lowest stack pointer at any stack instruction.

Needs Python 3.11 or later, unicorn 2.1.4, LLVM's objcopy, nm and objdump, and the crate's
`thumbv7em-none-eabi` target.
"""
import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from unicorn import UC_ARCH_ARM, UC_HOOK_CODE, UC_MODE_MCLASS, UC_MODE_THUMB, Uc
from unicorn import arm_const as arm

from crate_build import ROOT, build_crate, link_entry

FLASH = 0x0800_0000
RETURN = FLASH + 0xFF000
RAM = 0x2000_0000
STACK_BASE = RAM + 0x10000
STACK = RAM + 0x20000
TARGET = "thumbv7em-none-eabi"
KEYSTONE_UI_TASK_STACK = 26 * 1024


def build(work):
    release = build_crate(TARGET, work)
    script = work / "link.ld"
    script.write_text("ENTRY(verify_vector)\nSECTIONS { . = 0x08000000; "
                      ".text : { *(.text.verify_vector) *(.text*) } .rodata : { *(.rodata*) } }")
    elf = work / "verify.elf"
    link_entry(TARGET, release, "mclass_verify.rs", elf, "bin", [f"-T{script}"])
    binary = work / "verify.bin"
    subprocess.run(["llvm-objcopy", "-O", "binary", elf, binary], check=True)
    symbols = subprocess.check_output(["llvm-nm", elf], text=True)
    entry = next(int(line.split()[0], 16) for line in symbols.splitlines() if line.endswith(" T verify_vector"))
    return elf, binary.read_bytes(), entry


def stack_instructions(elf):
    listing = subprocess.check_output(["llvm-objdump", "--no-show-raw-insn", "-d", elf], text=True)
    addresses = []
    for line in listing.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+(\S+)\s+(.*)", line)
        if not match:
            continue
        address, mnemonic, operands = match.groups()
        # Conditional returns, single-register push and pop aliases, and SP writeback.
        if (mnemonic.startswith(("push", "pop")) or operands.startswith(("sp,", "sp!"))
                or re.search(r"\[sp[^\]]*\](?:!|,)", operands)):
            addresses.append(int(address, 16))
    if not addresses:
        raise RuntimeError("no stack instructions in the verifier")
    return addresses


def run_model(model, binary, entry, vectors, addresses, failures):
    cpu = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS)
    cpu.ctl_set_cpu_model(model)
    cpu.mem_map(FLASH, 0x100000)
    cpu.mem_write(FLASH, binary)
    cpu.mem_map(RAM, 0x4000)
    cpu.mem_map(STACK_BASE, STACK - STACK_BASE)
    lowest_sp = STACK

    def observe_sp(cpu, address, size, data):
        nonlocal lowest_sp
        lowest_sp = min(lowest_sp, cpu.reg_read(arm.UC_ARM_REG_SP))

    for address in addresses:
        cpu.hook_add(UC_HOOK_CODE, observe_sp, begin=address, end=address)
    key = (vectors / "pk.bin").read_bytes()
    cpu.mem_write(RAM, key + b"\x00")
    deepest, decisions = 0, 0
    for number in range(130, 140):
        message = (vectors / f"{number}.msg").read_bytes()
        signature = (vectors / f"{number}.sig").read_bytes()
        cpu.mem_write(RAM + 0x2000, signature + b"\x00")
        cases = [("published", message, len(key), len(signature), 1),
                 ("message with one more byte", message + b"\x00", len(key), len(signature), 0),
                 ("signature one byte short", message, len(key), len(signature) - 1, 0),
                 ("signature one byte long", message, len(key), len(signature) + 1, 0),
                 ("key one byte short", message, len(key) - 1, len(signature), 0),
                 ("key one byte long", message, len(key) + 1, len(signature), 0)]
        for label, candidate, key_len, sig_len, expected in cases:
            cpu.mem_write(RAM + 0x1000, candidate)
            for fill in (0x55, 0xAA):
                pattern = bytes([fill]) * (STACK - STACK_BASE)
                cpu.mem_write(STACK_BASE, pattern)
                lowest_sp = STACK
                cpu.reg_write(arm.UC_ARM_REG_R0, key_len)
                cpu.reg_write(arm.UC_ARM_REG_R1, len(candidate))
                cpu.reg_write(arm.UC_ARM_REG_R2, sig_len)
                cpu.reg_write(arm.UC_ARM_REG_SP, STACK)
                cpu.reg_write(arm.UC_ARM_REG_LR, RETURN | 1)
                cpu.emu_start(entry | 1, RETURN, timeout=30_000_000)
                returned = (cpu.reg_read(arm.UC_ARM_REG_PC) == RETURN and cpu.reg_read(arm.UC_ARM_REG_SP) == STACK)
                result = cpu.reg_read(arm.UC_ARM_REG_R0)
                if not returned or result != expected:
                    failures.append(f"vector {number}, {label}: returned={returned}, result {result}, expected {expected}")
                after = cpu.mem_read(STACK_BASE, len(pattern))
                changed = len(pattern) - next((n for n, byte in enumerate(after) if byte != fill), len(pattern))
                deepest = max(deepest, changed, STACK - lowest_sp)
            decisions += 1
    return decisions, deepest


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--stack-bound", type=int, default=KEYSTONE_UI_TASK_STACK)
    args = parser.parse_args()
    failures = []
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        elf, binary, entry = build(work)
        addresses = stack_instructions(elf)
        for name, model in [("M4", arm.UC_CPU_ARM_CORTEX_M4), ("M7", arm.UC_CPU_ARM_CORTEX_M7)]:
            decisions, deepest = run_model(model, binary, entry, ROOT / "vectors", addresses, failures)
            print(f"Cortex-{name}: {decisions} decisions, deepest stack use {deepest} bytes "
                  f"(bound {args.stack_bound})")
            if deepest > args.stack_bound:
                failures.append(f"Cortex-{name}: {deepest} stack bytes exceed {args.stack_bound}")
    if failures:
        print("device-testing-23 failures:", *failures, sep="\n  ", file=sys.stderr)
        return 1
    print("device-testing-23: every decision matches and the stack stays within the bound")
    return 0


if __name__ == "__main__":
    sys.exit(main())
