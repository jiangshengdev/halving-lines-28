#!/usr/bin/env bash
# Reproduce the local export comparisons on Linux, with Lean v4.37.0.
# Start in a clean trusted checkout. Palomar runs a separate full preflight.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lake build H28 Challenge Solution
# Same primitive list and names as Lake.CLI.Check.compareIt for this config.
targets=(Quot Quot.mk Quot.lift Quot.ind PalomarH28.maximum propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
  Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
for m in Challenge Solution; do
  lake env leanexport "$m" -- "${targets[@]}" >"$work/$m.jsonl"
done
sha256sum "$work/Challenge.jsonl" "$work/Solution.jsonl"
judge() {
  lake comparator --config comparator.json \
    --challenge-from-export "$work/$1.jsonl" --solution-from-export "$work/$2.jsonl"
}
judge Challenge Solution
con-ron --jobs=2 --verified "$work/Solution.jsonl"
python3 -I -B -S - "$work" <<'PY'
from pathlib import Path
import json, sys
d = Path(sys.argv[1])
(d / "nano.json").write_text(json.dumps({
    "use_stdin": False, "export_file_path": str((d / "Solution.jsonl").resolve()),
    "permitted_axioms": ["propext","Quot.sound","Classical.choice"],
    "unpermitted_axiom_hard_error": False, "num_threads": 2,
    "nat_extension": True, "string_extension": True
}))
PY
nanoda_bin "$work/nano.json"
sed 's/} 63 := by/} 64 := by/' Challenge.lean >"$work/Wrong.lean"
lake env lean --root="$work" -o "$work/Wrong.olean" "$work/Wrong.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; leanexport Wrong -- "$@"' \
  _ "$work" "${targets[@]}" >"$work/Wrong.jsonl"
expect_rejection() {
  local diagnostic=$1
  shift
  if "$@" >"$work/negative.log" 2>&1; then
    echo "Unexpected acceptance" >&2
    exit 1
  fi
  grep -F -- "$diagnostic" "$work/negative.log"
}
expect_rejection 'theorem statement do not match' judge Wrong Solution
expect_rejection "Illegal axiom detected: 'sorryAx'" judge Challenge Challenge
cp H28/Finite/P799.lean "$work"
cp -r H28/Finite/Price "$work"
table="$work/Price/n09e247a704d1007d.bin"
bytes=$(wc -c <"$table")
head -c "$bytes" /dev/zero >"$table"
expect_rejection 'dense 7 c0' lake env lean --root="$work" "$work/P799.lean"
# In the corrupted copy, check the opposite Boolean result in the kernel.
sed -n '1,/^private theorem d0 /p' "$work/P799.lean" |
  sed 's/^private theorem d0 \(.*\) = true :=/private theorem invalid \1 = false :=/' >"$work/Counter.lean"
echo 'end H28.Finite.Profile.P799' >>"$work/Counter.lean"
grep -F 'private theorem invalid : dense 7 c0 p0.price p1.price = false' "$work/Counter.lean"
lake env lean --root="$work" "$work/Counter.lean"
echo 'PASS  Comparator, con-ron, NanoDa and all three negative controls.'
