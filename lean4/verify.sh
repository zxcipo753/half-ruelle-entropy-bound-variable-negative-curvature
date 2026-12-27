#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$(uname -s)" = Linux
export LC_ALL=C.UTF-8
test "${CUDA_VISIBLE_DEVICES-unset}" = ""
test "$OMP_NUM_THREADS:$OPENBLAS_NUM_THREADS:$MKL_NUM_THREADS" = 1:1:1
test "$LEAN_NUM_THREADS:$LAKE_JOBS:$RAYON_NUM_THREADS" = 4:4:4
test "$(awk '/^Cpus_allowed_list:/ {print $2}' /proc/self/status)" = 4-11
test "$(ps -o ni= -p $$ | tr -d ' ')" = 15
if [[ ! -d .lake/packages/mathlib/.lake/build ]]; then lake exe cache get; fi
prev=$(mktemp -d .prior.XXXXXX)
for item in .lake/build .lake/config evidence SHA256SUMS verification.json Ruelle.ndjson.xz; do
  if [[ -e "$item" ]]; then mv "$item" "$prev/"; fi
done
test ! -e .lake/build
test ! -e Ruelle.ndjson
trap 'rm -f -- Ruelle.ndjson' EXIT
mkdir -p evidence
{
  date -u +%FT%TZ
  grep Cpus_allowed_list /proc/self/status
  echo "project build and config absent, dependency cache retained"
  lean --version
  lake --version
  git -C .lake/packages/mathlib rev-parse HEAD
  ps -o ni= -p $$
  env | grep -E '^(CUDA_VISIBLE_DEVICES|OMP_NUM_THREADS|LEAN_NUM_THREADS|LAKE_JOBS|RAYON_NUM_THREADS|MKL_NUM_THREADS|OPENBLAS_NUM_THREADS)='
} > evidence/environment.log
for tool in lean lake leanchecker leanexport leanchecker-paranoid nanoda_bin; do
  (cd "$(lean --print-prefix)/bin" && sha256sum "$tool")
done > evidence/tools.sha256
: > evidence/stages.log
stage() {
  local id=$1 tick=$SECONDS rc=0
  shift
  "$@" >"evidence/$id.log" 2>&1 || rc=$?
  echo "$id $rc $((SECONDS-tick)) $*" | tee -a evidence/stages.log
  if ((rc)); then tail -50 "evidence/$id.log"; exit "$rc"; fi
}
awk '/^(theorem|def) /{print "Ruelle." $2} /^noncomputable def /{print "Ruelle." $3}' Ruelle/*.lean > evidence/roots.txt
{ echo 'import Ruelle'; awk '/^theorem /{print "#print axioms Ruelle." $2}' Ruelle/*.lean; } > Audit.lean
sed 's/^#print axioms/#check/' Audit.lean > Statements.lean
for decl in IsPartition Disperses stepMap matrixWord observed splitCost twist; do
  echo "#print Ruelle.$decl" >> Statements.lean
done
sha256sum Ruelle.lean Ruelle/*.lean Audit.lean Statements.lean lean-toolchain lake-manifest.json lakefile.toml nanoda.json verify.sh scan_export.py receipt.py evidence/roots.txt > evidence/inputs.sha256
stage build lake --wfail build
python3 - <<'PYOPTIONS' > evidence/options.json
import json
from pathlib import Path
expected = {"autoImplicit":False,"relaxedAutoImplicit":False,"warningAsError":True}
verified = {}
for src in [Path("Ruelle.lean"), *sorted(Path("Ruelle").glob("*.lean"))]:
    cfg = (Path(".lake/build/ir")/src).with_suffix(".setup.json")
    options = json.loads(cfg.read_text())["options"]
    if any(options.get(k) != v for k,v in expected.items()):
        raise ValueError(str(src))
    verified[str(src)] = options
print(json.dumps(verified, indent=2))
PYOPTIONS
strict=(-j 4 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
stage axioms lake env lean "${strict[@]}" Audit.lean
stage statements lake env lean "${strict[@]}" Statements.lean
# With no module filter the driver replays every local module.
stage leanchecker lake env leanchecker --verbose
stage export bash -c 'lake env leanexport Ruelle -- $(cat evidence/roots.txt) > Ruelle.ndjson'
head -1 Ruelle.ndjson > evidence/metadata.json
sha256sum Ruelle.ndjson > evidence/export.sha256
stage paranoid lake env leanchecker-paranoid --from-export Ruelle.ndjson
sha256sum -c evidence/export.sha256
stage nanoda lake env nanoda_bin nanoda.json
sha256sum -c evidence/export.sha256
sha256sum -c evidence/inputs.sha256
python3 scan_export.py < Ruelle.ndjson > evidence/declarations.json
stage compress xz -T3 -2 -kf Ruelle.ndjson
sha256sum Ruelle.ndjson.xz > evidence/compressed.sha256
sha256sum -c evidence/compressed.sha256
xz -dc Ruelle.ndjson.xz | sha256sum | diff - <(awk '{print $1 "  -"}' evidence/export.sha256)
echo "compressed SHA-256 and decompressed SHA-256 verified" > evidence/roundtrip.log
rm Ruelle.ndjson
test ! -e Ruelle.ndjson
python3 receipt.py
sha256sum -c SHA256SUMS
