#!/usr/bin/env bash
# Rebuild and replay in a fresh directory. No files in the checkout are changed.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# != 0 ]]; then
  echo "Usage: ./verify.sh" >&2
  exit 2
fi
sha256sum --check --strict --quiet SHA256SUMS
echo "Release file hashes match."
# Match the audit environment even on GitHub Actions (Mathlib Tactic.Says).
unset CI
exec python3 -I -B -S lean/tools/verify.py
