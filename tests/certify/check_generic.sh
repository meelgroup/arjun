#!/bin/sh
# check_generic.sh CONVERTER CHECK_SIMPLIFY|none CNF PROOF: the generic checker accepts the converted proof, but not without one of its steps
python3 "$1" "$3" "$4" "$4" || exit 1
[ "$2" = none ] && exit 0
out=$("$2" "$4.cert" "$4.input")
case $out in PROVEN\ *) ;; *) echo "the generic checker says: $out" >&2; exit 1;; esac
grep -v ' := follows ' "$4.cert" > "$4.bad.cert"
out=$("$2" "$4.bad.cert" "$4.input")
case $out in REJECTED\ *) ;; *) echo "without a step, the generic checker says: $out" >&2; exit 1;; esac
