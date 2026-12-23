#!/usr/bin/env bash
# Compile in isolation and avoid recording the build time in the output.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--check) ;;
  *) echo "Usage: ./preprint/build.sh [--check]" >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1 TZ=UTC
python3 -I -B figure.py "$work/witness.pdf"
cp halving-lines.tex "$work/"
(
  cd "$work"
  for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape halving-lines.tex >build.log ||
      { tail -n 35 build.log; exit 1; }
  done
  if grep -E 'Overfull|undefined references|LaTeX Warning:|Missing character:' halving-lines.log; then
    exit 1
  fi
)
if [[ "${1:-}" == "--check" ]]; then
  cmp "$work/halving-lines.pdf" halving-lines.pdf
  echo "The rebuilt preprint matches byte for byte."
else
  cp "$work/halving-lines.pdf" halving-lines.pdf
fi
