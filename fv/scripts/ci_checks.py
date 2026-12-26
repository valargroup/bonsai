"""Text-level checks of the formalization that need no Lean build.

Run from the repository root or from fv/:  python3 -I fv/scripts/ci_checks.py
Add --update-reviewed to rewrite fv/REVIEWED after reviewing the changes to the reviewed files.

The checks that run on source text, without a Lean build:
  1. every file under a directory of REVIEWED_DIRS, and every file of REVIEWED_FILES, matches
     its hash in REVIEWED;
  2. no `sorry` in any file;
  3. the standard-model modules (STANDARD_MODEL) do not import, even transitively, the
     oracle declaration or any other module of ORACLE_MODULES; the modules of
     ORACLE_STATEMENTS, which state the standard-model theorem about the oracle experiment,
     may import the oracle declaration and nothing else of ORACLE_MODULES;
  4. no `axiom` declaration and no use of `native_decide` or `bv_decide` (outside comments).
The release-theorem and axiom checks need a build and run in Audit.lean.
"""

import hashlib
import re
import sys
from pathlib import Path

FV = Path(__file__).resolve().parent.parent
SKIP_DIRS = {".lake"}
# The directories whose files a reviewer signs off in REVIEWED: the specification and the
# security statements.
REVIEWED_DIRS = ("BonsaiSpec",)
# Review the statements, byte and key readers, and the handwritten definitions on which
# the generated code depends. The generated files are checked by extract.sh instead.
REVIEWED_FILES = (
    "BonsaiProof/Theorems.lean",
    "Extracted/TypesExternal.lean", "Extracted/FunsExternal.lean",
    "Refinement/Extracted/Simd/TypesExternal.lean", "Refinement/Extracted/Simd/FunsExternal.lean",
    "Refinement/Bytes.lean", "Refinement/Readers.lean",
    "Refinement/Statements.lean", "Refinement/Theorems.lean",
)
# The standard-model modules, as module names or prefixes of module names: they treat the hash
# as a function and must not reach the oracle declaration. They are the specification, the
# notions, and the proof folders below the ROM line: the generic lemmas, the arithmetic, the
# lemmas about the specification and the standard-model theorem. The refinement of the Rust
# verifier and of the Rust signer is among them.
STANDARD_MODEL = (
    "BonsaiSpec.Scheme", "BonsaiSpec.Concrete", "BonsaiSpec.Security.Notions",
    "BonsaiProof.Generic", "BonsaiProof.Numerics", "BonsaiProof.Scheme",
    "BonsaiProof.StandardModel", "Extracted", "Refinement",
)
# The oracle declaration.
ORACLE_DECLARATION = "BonsaiSpec.Security.Oracle"
# The modules, or prefixes of module names, that the standard-model modules must not import: the
# oracle declaration and the proof folders of the random-oracle and compression models.
ORACLE_MODULES = (ORACLE_DECLARATION, "BonsaiProof.ROM", "BonsaiProof.Compression")
# The standard-model modules that state a fact about the experiment of
# BonsaiSpec/Security/Games.lean: the experiment with every hash query answered by a table, and
# the standard-model theorem in the form of BonsaiSpec/Security/Statements.lean. That experiment
# is a program over the hash oracles, so these modules import the oracle declaration, through
# BonsaiSpec/Security/Games.lean or BonsaiSpec/Security/Statements.lean. They may import nothing
# else of ORACLE_MODULES, and no other standard-model module may import them.
ORACLE_STATEMENTS = (
    "BonsaiProof.StandardModel.Bridge",
    "BonsaiProof.StandardModel.TableExperiment",
    "BonsaiProof.StandardModel.GamesBound",
)


def lean_files():
    for path in sorted(FV.rglob("*.lean")):
        rel = path.relative_to(FV)
        if rel.parts[0] in SKIP_DIRS:
            continue
        yield rel


def module_name(rel):
    return ".".join(rel.with_suffix("").parts)


def matches(name, prefixes):
    """Whether the module `name` is one of `prefixes` or lies below one of them."""
    return any(name == prefix or name.startswith(prefix + ".") for prefix in prefixes)


def reviewed_hashes():
    reviewed = [
        rel for rel in lean_files()
        if rel.parts[0] in REVIEWED_DIRS or rel.as_posix() in REVIEWED_FILES
    ]
    lines = []
    for rel in reviewed:
        digest = hashlib.sha256((FV / rel).read_bytes()).hexdigest()
        lines.append(f"{digest}  {rel.as_posix()}")
    return lines


def check_reviewed(update):
    record = FV / "REVIEWED"
    text = record.read_text()
    header = [line for line in text.splitlines() if line.startswith("#")]
    recorded = [line for line in text.splitlines() if line and not line.startswith("#")]
    current = reviewed_hashes()
    if update:
        record.write_text("\n".join(header + current) + "\n")
        print(f"REVIEWED: recorded {len(current)} files")
        return []
    errors = []
    for line in sorted(set(current) - set(recorded)):
        errors.append(f"REVIEWED: not reviewed: {line.split('  ', 1)[1]}")
    for line in sorted(set(recorded) - set(current)):
        errors.append(f"REVIEWED: stale entry: {line.split('  ', 1)[1]}")
    for name in REVIEWED_FILES:
        if not (FV / name).is_file():
            errors.append(f"REVIEWED: missing file: {name}")
    return errors


SORRY = re.compile(r"\bsorry\b")


def check_sorry():
    errors = []
    for rel in lean_files():
        code = strip_comments((FV / rel).read_text())
        for number, line in enumerate(code.splitlines(), 1):
            if SORRY.search(line):
                errors.append(f"sorry: {rel}:{number}")
    return errors


IMPORT = re.compile(r"^\s*import\s+(.+)$")


def imports(rel):
    names = []
    for line in (FV / rel).read_text().splitlines():
        match = IMPORT.match(line)
        if match:
            names.extend(match.group(1).split())
    return names


def check_rom_line():
    graph = {module_name(rel): imports(rel) for rel in lean_files()}
    errors = []
    for module in graph:
        if not matches(module, STANDARD_MODEL):
            continue
        seen, stack, parent = {module}, [module], {}
        while stack:
            current = stack.pop()
            for dep in graph.get(current, []):
                if dep not in graph or dep in seen:
                    continue
                seen.add(dep)
                parent[dep] = current
                if matches(dep, ORACLE_MODULES) and not (
                        module in ORACLE_STATEMENTS and dep == ORACLE_DECLARATION):
                    chain = [dep]
                    while chain[-1] != module:
                        chain.append(parent[chain[-1]])
                    errors.append("ROM line: " + " <- ".join(chain))
                stack.append(dep)
    return errors


def strip_comments(text):
    """The Lean source with block comments (nested) and line comments blanked out."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


FORBIDDEN = (
    (re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|unsafe)\s+)*axiom\s"),
     "axiom declaration"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bbv_decide\b"), "bv_decide"),
)


def check_forbidden():
    errors = []
    for rel in lean_files():
        code = strip_comments((FV / rel).read_text())
        for number, line in enumerate(code.splitlines(), 1):
            for pattern, what in FORBIDDEN:
                if pattern.search(line):
                    errors.append(f"{what}: {rel}:{number}")
    return errors


def main():
    update = "--update-reviewed" in sys.argv[1:]
    errors = (
        check_reviewed(update) + check_sorry() + check_rom_line() + check_forbidden()
    )
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        print(f"{len(errors)} check(s) failed", file=sys.stderr)
        return 1
    print("fv checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
