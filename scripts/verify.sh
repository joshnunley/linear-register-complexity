#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  ""|--env) ;;
  *) echo "Usage: bash scripts/verify.sh [--env]" >&2; exit 2 ;;
esac
if command -v sha256sum >/dev/null; then
  sha256sum --check evidence/lean.sha256
else
  shasum -a 256 -c evidence/lean.sha256
fi
if [[ "${1:-}" = --env ]]; then
  exec python3 -B scripts/audit.py
fi
exec lake env python3 -B scripts/audit.py
