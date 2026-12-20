"""Verify distributed file bytes and the named Lean dependency reports."""
import argparse
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT_COUNT = 54


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inventory(tracked):
    """Use the Git path list in CI. Archives can check the listed files alone."""
    manifest = ROOT / "CHECKSUMS.sha256"
    expected = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
        require(match, f"Invalid inventory row {line!r}")
        digest, name = match.groups()
        require(name not in expected and name != manifest.name, f"Repeated or circular path {name}")
        path = ROOT / name
        require(not path.is_symlink() and ROOT in path.resolve().parents, f"Invalid path {name}")
        expected[name] = digest
    require(expected, "Empty inventory")
    if tracked is not None:
        paths = tracked.read_bytes().decode("utf-8").split("\0")
        require(paths.pop() == "" and len(paths) == len(set(paths)), "Invalid Git path list")
        difference = (set(expected) | {manifest.name}) ^ set(paths)
        require(not difference, f"Inventory differs from Git at {sorted(difference)}")
    for name, digest in expected.items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        require(digest == actual, f"SHA-256 mismatch in {name}")
    print(f"Verified {len(expected)} distributed files")


def reports(actual):
    source = (ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    names = re.findall(r"(?m)^[ \t]*#print axioms[ \t]+(\S+)[ \t]*$", source)
    require(len(names) == len(set(names)) == REPORT_COUNT, "Unexpected declaration list")
    # Lean wraps long dependency lists after commas. Preserve report boundaries.
    lines = re.sub(r",\n[ \t]+", ", ", actual.read_text(encoding="utf-8")).splitlines()
    require(len(lines) == len(names), "Unexpected number of Lean reports")
    for name, line in zip(names, lines):
        prefix = f"'{name}' "
        require(line.startswith(prefix), f"Expected the report for {name}")
        text = line[len(prefix):]
        if text == "does not depend on any axioms":
            continue
        result = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", text)
        require(result, f"Malformed report for {name}")
        deps = result.group(1).split(", ")
        require(len(deps) == len(set(deps)) and set(deps) <= ALLOWED,
                f"Unexpected dependencies for {name}: {deps}")
    saved = (ROOT / "lean" / "ExpectedAxioms.txt").read_text(encoding="utf-8").splitlines()
    require(lines == saved, "Fresh dependencies differ from the published reports")
    print(f"Verified {len(names)} named reports under Lean 4.35.0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tracked", type=Path, help="Output of git ls-files -z")
    parser.add_argument("--axioms", type=Path, help="Fresh Lean output for VerifyAxioms.lean")
    args = parser.parse_args()
    inventory(args.tracked)
    if args.axioms is not None:
        reports(args.axioms)
