"""Clean verification of the checked-in Lean inputs, using only the standard library."""
from difflib import unified_diff
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from subprocess import PIPE, STDOUT, run
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parents[1]
RECEIPTS = BASE.parent / "audit"
PROOF_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml",
               "H28.lean", "Challenge.lean", "Solution.lean", "comparator.json", "Audit.lean", "Replay.lean", "audit/Routes.lean")
MODULE = "H28"
PRINCIPAL = "H28.halving_lines_28"


def copy_inputs(work):
    paths = [BASE / rel for rel in PROOF_FILES]
    paths += [p for p in (BASE / "H28").rglob("*") if p.suffix in {".lean", ".bin"}]
    manifest = []
    for src in sorted(paths, key=lambda p: p.relative_to(BASE).as_posix()):
        rel = src.relative_to(BASE)
        if src.is_symlink() or not src.is_file():
            raise ValueError(f"Expected a regular input file at {rel}")
        dest = work / rel
        dest.parent.mkdir(exist_ok=True, parents=True)
        data = src.read_bytes()
        dest.write_bytes(data)
        manifest.append(f"{sha256(data).hexdigest()}  {rel.as_posix()}\n")
    digest = sha256("".join(manifest).encode()).hexdigest()
    return f"{len(paths)} Lean inputs including certificates\nSHA256 of input manifest  {digest}\n"


def git(path, *args):
    return run(["git", "-C", path, *args], check=True, text=True, stdout=PIPE).stdout.strip()


def fetch(work):
    packages = json.loads((work / "lake-manifest.json").read_bytes())["packages"]
    for pkg in packages:
        name, rev, url = (pkg[k] for k in ("name", "rev", "url"))
        if (pkg["type"] != "git" or not re.fullmatch(r"[\w-]+", name) or
                not re.fullmatch(r"[a-f0-9]{40}", rev) or
                not re.fullmatch(r"https://github.com/leanprover(?:-community)?/[\w.-]+", url)):
            raise ValueError("Expected a pinned Lean dependency")
        path = work / ".lake" / "packages" / name
        path.mkdir(parents=True)
        print(f"Fetching {name} {rev}", flush=True)
        git(path, "init", "--quiet")
        git(path, "remote", "add", "origin", url)
        git(path, "fetch", "--quiet", "--no-tags", "--depth=1", "origin", rev)
        git(path, "checkout", "--quiet", "--detach", rev)
    return packages


def check_dependencies(work, packages):
    for pkg in packages:
        path = work / ".lake" / "packages" / pkg["name"]
        if (git(path, "rev-parse", "HEAD") != pkg["rev"] or
                git(path, "status", "--porcelain", "--untracked-files=no")):
            raise ValueError(f"Changed dependency {pkg['name']}")
    if (work / "lake-manifest.json").read_bytes() != (BASE / "lake-manifest.json").read_bytes():
        raise ValueError("Lake changed the lock file")


def inspect(work, *args):
    cmd = ["lake", "env", "lean", "-j1", "-s", "65536", "-DwarningAsError=true", *args]
    result = run(cmd, cwd=work, stdout=PIPE, stderr=STDOUT, encoding="utf-8")
    if result.returncode or re.search("PANIC|uncaught exception|error:", result.stdout):
        raise RuntimeError(result.stdout)
    return result.stdout


def audit(work):
    roots = re.findall(r"^#print axioms (\S+)\s*$", (work / "Audit.lean").read_text(),
                       flags=re.MULTILINE)
    if PRINCIPAL not in roots or len(set(roots)) != len(roots):
        raise ValueError("Missing principal theorem or repeated theorem")
    print(f"Checking types, axioms and proof dependencies for {len(roots)} roots", flush=True)
    axioms = inspect(work, "Audit.lean")
    routes = inspect(work, "--run", "audit/Routes.lean", MODULE)
    replay = inspect(work, "--run", "Replay.lean", MODULE, *roots)
    printed = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                         axioms, flags=re.MULTILINE)
    checked = re.findall(r"^verified (\S+)  axioms #\[([^\]]*)\]$", replay, flags=re.MULTILINE)
    if [name for name, _ in printed] != roots or [name for name, _ in checked] != roots:
        raise ValueError("Incomplete or out-of-order axiom list")
    for (name, before), (_, after) in zip(printed, checked):
        found = set(after.split(", ")) if after else set()
        expected = set(before.split(", ")) if before else set()
        if found != expected or not found.issubset({"propext", "Classical.choice", "Quot.sound"}):
            raise ValueError(f"Unexpected axioms for {name}")
    print(replay.splitlines()[0], flush=True)
    print(next(line for line in replay.splitlines() if line.startswith("verified " + PRINCIPAL + " ")))
    return {"axioms.txt": axioms, "routes.txt": routes, "replay.txt": replay}


def compare(name, text):
    expected = (RECEIPTS / name).read_text()
    if text != expected:
        delta = unified_diff(expected.splitlines(True), text.splitlines(True),
                             fromfile=f"audit/{name}", tofile="fresh run")
        raise ValueError("Receipt mismatch\n" + "".join(delta))


def main():
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS", "LAKE_HOME"):
        os.environ.pop(key, None)
    os.environ.update(LEAN_NUM_THREADS="2", GIT_TERMINAL_PROMPT="0",
                      MATHLIB_NO_CACHE_ON_UPDATE="1")
    with TemporaryDirectory(prefix="halving28-") as tmp:
        work = Path(tmp)
        compare("inputs.txt", copy_inputs(work))
        version = run(["lean", "--version"], cwd=work, check=True, stdout=PIPE, text=True).stdout
        print(version, end="", flush=True)
        if "version 4.37.0," not in version or "commit 8ace68f13a4e" not in version:
            raise ValueError("Install the exact Lean release specified in lean/lean-toolchain")
        packages = fetch(work)
        check_dependencies(work, packages)
        imports = sorted({line.split()[2] for src in (work / "H28").rglob("*.lean")
                          for line in src.read_text().splitlines()
                          if line.startswith("public import Mathlib.")})
        run(["lake", "exe", "cache", "get", *imports], check=True, cwd=work)
        # Avoid elaborating two large certificate modules simultaneously.
        for suffix in ("Finite.P799", "Finite.P979", "Finite.P997", "Finite.P889",
                       "Finite.P898", "Finite.P988", "Finite.Terminal", "Finite.Occupancy",
                       "Finite.Reasons", "Join.J799", "Join.J889", "Join.J889a", "Join.J889b",
                       "Join.J889c"):
            run(["lake", "build", "H28." + suffix], check=True, cwd=work,
                env=dict(os.environ, LEAN_NUM_THREADS="1"))
        run(["lake", "build", "H28", "Challenge", "Solution"], check=True, cwd=work)
        for source in [work / "H28.lean", *(work / "H28").rglob("*.lean")]:
            obj = work / ".lake/build/lib/lean" / source.relative_to(work).with_suffix(".olean")
            if not obj.is_file():
                raise ValueError(f"Module did not build: {source.name}")
        check_dependencies(work, packages)
        for name, text in audit(work).items():
            compare(name, text)
    print("PASS  Clean build, theorem statements, axioms, proof routes and replay all match.")


if __name__ == "__main__":
    main()
