"""Tie Ledger timing runs to the reference signatures.

host/measure_ledger.py writes one run per fresh setup: messages 130 through 159, then any
checked-in vector messages, each with its signature's SHA-256 and the run's provenance. A run
marked current counts only if every signature hash equals the reference signer's, so its timings
measure the construction that the vectors pin. Runs marked historical are reported and not
counted. The script exits 0 when at least one run is current and every current run
reproduces the reference.
"""
import argparse
import csv
from decimal import Decimal
from pathlib import Path
from statistics import median

VECTORS = Path(__file__).resolve().parents[1] / "vectors"
HASHES = VECTORS / "ledger-signature-hashes.csv"
SUMS = VECTORS / "SHA256SUMS"
MESSAGES = [str(number) for number in range(130, 160)]
# The source commit of the measured build, the SHA-256 of its application, the device OS, how
# the host reached the device, and whether the build is still the current construction.
PROVENANCE = ("revision", "app_hash", "os_version", "transport", "status")
STATUSES = ("current", "historical")


def reference_hashes():
    """The reference signature hash of each message: numbers 130 through 159 from HASHES, and
    each checked-in vector `NAME.sig` from SUMS under NAME. The vector test generates both files,
    so a vector that a later change adds to SUMS needs no edit here."""
    hashes = {}
    for line in SUMS.read_text().splitlines():
        digest, name = line.split()
        hashes[name.removesuffix(".sig")] = digest
    with HASHES.open(newline="") as source:
        hashes.update((row["message"], row["signature_sha256"]) for row in csv.DictReader(source))
    return hashes


def seconds(value):
    value = Decimal(value)
    if not value.is_finite() or value <= 0:
        raise ValueError("expected a finite positive elapsed time in seconds")
    return value


def read_runs(path):
    """Split the samples into runs: consecutive rows with one device, setup and provenance."""
    with path.open(newline="") as source:
        reader = csv.DictReader(source)
        missing = [column for column in PROVENANCE if column not in (reader.fieldnames or ())]
        if missing:
            raise ValueError(f"{path} lacks the provenance columns {', '.join(missing)}")
        rows = list(reader)
    runs = []
    for row in rows:
        if not all(row[column] for column in PROVENANCE):
            raise ValueError(f"message {row['message']} has an empty provenance field")
        if row["status"] not in STATUSES:
            raise ValueError(f"status {row['status']!r} is neither current nor historical")
        identity = (row["device"], row["setup_s"], *(row[column] for column in PROVENANCE))
        if runs and runs[-1][0] == identity:
            runs[-1][1].append(row)
        else:
            runs.append((identity, [row]))
    if not runs:
        raise ValueError(f"{path} holds no samples")
    for _, run in runs:
        messages = [row["message"] for row in run]
        if messages[:len(MESSAGES)] != MESSAGES or len(set(messages)) != len(messages):
            raise ValueError("a run starts a setup, then signs messages 130 through 159 in order")
    return [run for _, run in runs]


def reproduces(run, hashes):
    """How many of the run's signatures equal the reference signer's."""
    return sum(hashes.get(row["message"]) == row["signature_sha256"] for row in run)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path, help="CSV produced by host/measure_ledger.py")
    args = parser.parse_args()
    hashes = reference_hashes()
    if not set(MESSAGES) <= hashes.keys():
        raise ValueError(f"{HASHES} lacks messages 130 through 159")
    passed = counted = 0
    for run in read_runs(args.csv):
        first = run[0]
        timings = sorted(seconds(row["sign_s"]) for row in run[:len(MESSAGES)])
        matches = reproduces(run, hashes)
        print(f"{first['device']} over {first['transport']}, OS {first['os_version']}, "
              f"app {first['app_hash']}, revision {first['revision']}: {first['status']}; "
              f"setup {seconds(first['setup_s'])} s, median {median(timings)} s, "
              f"nearest-rank p90 {timings[26]} s, max {timings[-1]} s; "
              f"reference signatures {matches}/{len(run)}")
        if first["status"] == "current":
            counted += 1
            passed += matches == len(run)
    if not counted:
        print("No current run: these timings measure no build of the current construction.")
    return 0 if counted and passed == counted else 1


if __name__ == "__main__":
    raise SystemExit(main())
