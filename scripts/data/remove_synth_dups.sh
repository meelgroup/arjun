#!/usr/bin/env bash
# Removes the logs and DB rows of the 39 duplicate synth benchmarks (meelgroup/manthan#27) and of the
# two space-named ctrl files of the old 595-file set, so every synth/manthan/bloqqer run has the 554.
# Usage: remove_synth_dups.sh [data dir, default build/data] [--doit]; without --doit only reports.
set -euo pipefail
dir=build/data; doit=0
for a in "$@"; do [[ $a == --doit ]] && doit=1 || dir=$a; done
cd "$dir"
shopt -s dotglob

dups=(
  "ActivityService2.qdimacs"
  "bobsynth01neg_all_bit_differing_from_cycle.qdimacs"
  "bobsynth04neg_all_bit_differing_from_cycle.qdimacs"
  "bobsynth06neg_all_bit_differing_from_cycle.qdimacs"
  "bobsynth07neg_all_bit_differing_from_cycle.qdimacs"
  "bobsynth08neg_all_bit_differing_from_cycle.qdimacs"
  "bobsynth09neg_all_bit_differing_from_cycle.qdimacs"
  "bobsynth11neg_all_bit_differing_from_cycle.qdimacs"
  "bobsynth13neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint05neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint06_all_bit_differing_from_cycle.qdimacs"
  "bobtuint06neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint11neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint12neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint13neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint14neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint15neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint16neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint17neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint18neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint19neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint20neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint21neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint22neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint23neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint24neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint25neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint26neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuint29neg_all_bit_differing_from_cycle.qdimacs"
  "bobtuintorneg_all_bit_differing_from_cycle.qdimacs"
  "ctrl.e_1.a_3.E_128.A_48.c_.w_3.s_26.asp.qdimacs"
  "ctrl.e_1.a_3.E_128.A_48.c_.w_5.s_1.asp.qdimacs"
  "ctrl.e_1.a_3.E_128.A_48.c_.w_5.s_60.asp.qdimacs"
  "ctrl.e_1.a_3.E_134.A_48.c_.w_9.s_40.asp.qdimacs"
  "GuidanceService2.qdimacs"
  "IterationService.qdimacs"
  "PhaseService.qdimacs"
  "Q_2-3_v-80-100_r-14.1.qdimacs"
  "query36_query25_1344n.qdimacs"
)
# The old runs cut "ctrl...asp .qdimacs.gz" at the space: "<asp>.cnf.gz.*", "<asp>.out_arjun", ".qdimacs.gz.*"
cut_names=("ctrl.e_1.a_3.E_122.A_48.c_.w_3.s_3.asp" "ctrl.e_1.a_3.E_128.A_48.c_.w_3.s_17.asp")

declare -A del
for b in "${dups[@]}"; do del[$b]=1; done
del[.qdimacs]=1

n=0
for d in out-synth-*/ out-manthan-*/ out-bloqqer-*/; do
  d=${d%/}; nd=0
  for p in "$d"/*; do
    f=${p##*/}
    [[ -f $p ]] || continue
    hit=0
    if [[ $f == *.qdimacs* ]]; then
      [[ -n ${del[${f%%.qdimacs*}.qdimacs]:-} ]] && hit=1
    else
      for c in "${cut_names[@]}"; do [[ $f == "$c".* ]] && hit=1; done
    fi
    if (( hit )); then
      nd=$((nd + 1))
      (( doit )) && rm -- "$p"
    fi
  done
  (( nd )) && echo "$d: $nd files"
  n=$((n + nd))
done
echo "files: $n"

in_list=$(printf "'%s.gz','%s.cnf.gz'," $(for b in "${dups[@]}"; do echo "$b $b"; done); printf "'%s'," "${cut_names[@]}"; printf "'%s.cnf.gz'," "${cut_names[@]}")
where="dirname not like 'out-2qbf-%' and fname in (${in_list%,})"
echo "DB rows: $(sqlite3 data.sqlite3 "select count(*) from arjun where $where")"
if (( doit )); then
  sqlite3 data.sqlite3 "delete from arjun where $where"
else
  echo "dry run, nothing removed: add --doit"
fi
