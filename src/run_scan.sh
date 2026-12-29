#!/bin/bash
# usage: run_scan.sh MODE LO HI STEP PREFIX
# MODE: dual | slot ; checkpoint: existing chunk with unresolved 0 is skipped
set -u
MODE=$1; LO=$2; HI=$3; STEP=$4; PREFIX=$5
cd "$(dirname "$0")/.."
mkdir -p results logs
lo=$LO
while [ "$lo" -le "$HI" ]; do
  hi=$((lo+STEP-1)); if [ "$hi" -gt "$HI" ]; then hi=$HI; fi
  out="results/${PREFIX}-${lo}-${hi}.txt"
  if [ -f "$out" ] && grep -qx "unresolved 0" "$out"; then
    echo "skip $out"
  else
    echo "run $MODE $lo $hi $(date -Is)"
    if [ "$MODE" = slot ]; then
      nice -n 10 ./scan282 --slot-scan "$lo" "$hi" "$out.tmp" && mv "$out.tmp" "$out"
    else
      nice -n 10 ./scan282 "$lo" "$hi" "$out.tmp" && mv "$out.tmp" "$out"
    fi
    echo "done $out $(date -Is)"
  fi
  lo=$((hi+1))
done
echo "ALL_DONE $MODE $LO $HI"
