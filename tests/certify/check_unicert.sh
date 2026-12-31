#!/bin/sh
# check_unicert.sh ARJUN CHECK_SIMPLIFY|none CERT CNF [OPTIONS]: the generic checker accepts the certificate, but not without one of its steps
arjun=$1; check=$2; cert=$3; cnf=$4
shift 4
"$arjun" --unicert "$cert" "$@" "$cnf" > "$cert.log" || exit 1
[ -e "$cert.tmp" ] && { echo "$cert.tmp is left" >&2; exit 1; }
[ "$check" = none ] && exit 0
out=$("$check" "$cert" "$cnf")
case $out in PROVEN\ *) ;; *) echo "the generic checker says: $out" >&2; exit 1;; esac
# Compressed, it is the same
"$arjun" --unicert "$cert.gz" "$@" "$cnf" > "$cert.log" || exit 1
gzip -dc "$cert.gz" | cmp - "$cert" || exit 1
out=$("$check" "$cert.gz" "$cnf")
case $out in PROVEN\ *) ;; *) echo "compressed, the generic checker says: $out" >&2; exit 1;; esac
grep -v ' := follows ' "$cert" > "$cert.bad"
out=$("$check" "$cert.bad" "$cnf")
case $out in REJECTED\ *) ;; *) echo "without a step, the generic checker says: $out" >&2; exit 1;; esac
