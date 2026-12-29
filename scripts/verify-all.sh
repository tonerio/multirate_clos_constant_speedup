#!/usr/bin/env bash
# Copyright 2026 tonerio. Licensed under the Apache License, Version 2.0.
# Replay every module separately; compare the public statements against the isolated challenge.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -ne 0 ]]; then echo "usage: $0" >&2; exit 2; fi
python3 scripts/check-finite.py
lake --wfail build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/AuditFrontier.lean
for source in MultirateClos/*.lean Challenge.lean Solution.lean Frontier/*.lean Frontier.lean; do
  name=${source%.lean}
  name=${name//\//.}
  printf 'Replaying %s\n' "$name"
  if [[ "$name" == "Frontier" ]]; then
    lake env leanchecker --fresh "$name"
  else
    lake env leanchecker "$name"
  fi
done
./scripts/verify-comparator.sh
