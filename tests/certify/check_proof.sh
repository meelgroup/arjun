#!/bin/sh
# check_proof.sh CERTIFY accepts|rejects TEXT CNF PROOF: also fails unless TEXT is in the output (rejects: a regex)
out=$("$1" --arjun "$4" "$5" 2>&1); got=$?
case $2 in
    accepts) want=0; verdict='s CERTIFIED PREPROCESSING'; how=-F;;
    rejects) want=1; verdict='s NOT CERTIFIED'; how=-e;;
esac
if [ "$got" -eq "$want" ] && echo "$out" | grep -qx "$verdict" && echo "$out" | grep -q $how "$3"; then exit 0; fi
echo "exit code $got, expected $want, '$verdict' and '$3' in:" >&2
echo "$out" >&2
exit 1
