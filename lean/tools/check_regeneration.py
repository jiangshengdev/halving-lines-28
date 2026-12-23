#!/usr/bin/env python3
"""Optional independent regeneration, never an input to the kernel replay."""
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parents[1]
REFERENCES = {
    "finite/occupancy.csv": "344eb7485a1b6c697b27b72cca1320c671953f81cca25bdac67984b5fb0830f8",
}
SCRIPTS = ("finite/make_profiles.py", "finite/make_attainment.py", "tools/make_joins.py")
OUTPUTS = (
    "H28/Finite/P[0-9]*.lean", "H28/Finite/Price/*.bin", "H28/Finite/Attainment.lean",
    "H28/Join/Tables.lean", "H28/Join/J[0-9]*.lean",
)


def prepare(root):
    for name, digest in REFERENCES.items():
        rel = Path(name)
        data = (BASE / rel).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"reference changed: {name}")
        print(digest, rel, flush=True)
        dest = root / rel
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(data)
    for rel in SCRIPTS:
        dest = root / rel
        dest.parent.mkdir(exist_ok=True, parents=True)
        copyfile(BASE / rel, dest)
    (root / "H28/Join").mkdir(parents=True)


def compare(root):
    count = size = 0
    for pattern in OUTPUTS:
        expected = sorted(x.relative_to(BASE) for x in BASE.glob(pattern))
        generated = sorted(x.relative_to(root) for x in root.glob(pattern))
        if not expected or expected != generated:
            raise ValueError(f"file set changed: {pattern}")
        for rel in expected:
            data = (root / rel).read_bytes()
            if data != (BASE / rel).read_bytes():
                raise ValueError(f"contents changed: {rel}")
            count += 1
            size += len(data)
        print(f"{pattern}: {len(expected)} files match byte for byte")
    print(f"Verified {count} regenerated files, {size} bytes")


def main():
    with TemporaryDirectory(prefix="h28-regen-") as tmp:
        root = Path(tmp) / "lean"
        prepare(root)
        for rel in SCRIPTS:
            args = ["--write"] if rel == "tools/make_joins.py" else []
            run([executable, "-I", "-B", "-S", rel, *args], cwd=root, check=True)
        compare(root)


if __name__ == "__main__":
    main()
