#!/bin/sh
# check_veripb.sh CONVERTER VERIPB|none NOT_CONVERTED CNF PROOF: also fails if another number of changes of the projection is left out
out=$(python3 "$1" "$4" "$5" "$5.veripb") || exit 1
got=$(echo "$out" | sed -n 's/^c NOT converted: \([0-9]*\) .*/\1/p')
[ "${got:-0}" = "$3" ] || { echo "$out, expected $3" >&2; exit 1; }
[ "$2" = none ] && exit 0
check() { "$2" -c "$5.veripb.opb" "$5.veripb.pbp" "$1" 2>&1 | grep -qx 's VERIFIED OUTPUT EQUIENUMERABLE'; }
check "$5.veripb-output.opb" "$2" "$3" "$4" "$5" || { echo "VeriPB rejects the proof" >&2; exit 1; }
# without a model, one more empty clause changes nothing
if grep -q '^ *>= 1' "$5.veripb-output.opb"; then sed '1s/;/x999999 ;/' "$5.veripb-output.opb"
else cat "$5.veripb-output.opb"; echo ">= 1 ;"; fi > "$5.veripb-bad.opb"
if check "$5.veripb-bad.opb" "$2" "$3" "$4" "$5"; then echo "VeriPB accepts another output" >&2; exit 1; fi
