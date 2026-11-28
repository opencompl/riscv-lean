#!/usr/bin/env bash
# Compare SoftFloat.Core against Berkeley TestFloat (built with SoftFloat's RISCV specialisation)
# for every operation used by the Sail RISC-V model, in all five rounding modes.
#
#   Test/testfloat.sh [level]      level 1 (default) or 2 (much larger; skips mulAdd)
#
# Expects TestFloat at .testdeps/berkeley-testfloat-3 (see README, "Testing").
set -u
cd "$(dirname "$0")/.."
LEVEL=${1:-1}
GEN=.testdeps/berkeley-testfloat-3/build/Linux-x86_64-GCC/testfloat_gen
EXE=.lake/build/bin/floattest
lake build floattest >/dev/null || exit 1
RMS=(near_even minMag min max near_maxMag)

jobs=()
for f in f16 f32 f64; do
  # mulAdd at level 2 has far too many cases; it is covered (6.1M cases per mode) at level 1
  if [ "$LEVEL" = 2 ]; then OPS="add sub mul div sqrt"; else OPS="add sub mul div mulAdd sqrt"; fi
  for op in $OPS; do
    for rm in 0 1 2 3 4; do jobs+=("$f"_"$op $rm -r${RMS[$rm]}"); done
  done
  for rm in 0 1 2 3 4; do
    jobs+=("$f"_roundToInt" $rm -r${RMS[$rm]} -notexact")
    jobs+=("$f"_roundToInt" $rm -r${RMS[$rm]} -exact")
    for i in i32 ui32 i64 ui64; do
      jobs+=("$f"_to_"$i $rm -r${RMS[$rm]} -exact")
      jobs+=("$i"_to_"$f $rm -r${RMS[$rm]}")
    done
  done
  for op in eq lt le lt_quiet le_quiet; do jobs+=("$f"_"$op 0"); done
done
for c in f16_to_f32 f16_to_f64 f32_to_f64 f32_to_f16 f64_to_f16 f64_to_f32 f32_to_bf16; do
  for rm in 0 1 2 3 4; do jobs+=("$c $rm -r${RMS[$rm]}"); done
done

# Runs are independent: run them in parallel (default: all cores; override with JOBS=n).
JOBS=${JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc)}
N=${#jobs[@]}
echo "testfloat: $N runs at level $LEVEL, $JOBS in parallel"
run_one() {
  local i=$1 fn rm opts exact="" out status
  read -r fn rm opts <<<"$2"
  [[ "$opts" == *"-exact"* ]] && exact=exact
  out=$($GEN -level "$LEVEL" $opts "$fn" | $EXE "$fn" "$rm" $exact)
  status=$?
  if [ $status -eq 0 ]; then
    printf '[%d/%d] %s\n' "$i" "$N" "$(tail -1 <<<"$out")"
  else
    printf '[%d/%d] FAIL %s\n%s\n' "$i" "$N" "$(tail -1 <<<"$out")" "$(head -5 <<<"$out")"
  fi
}
export -f run_one
export GEN EXE LEVEL N
results=$(for k in "${!jobs[@]}"; do printf '%d\t%s\n' "$((k + 1))" "${jobs[$k]}"; done |
  xargs -P "$JOBS" -L 1 bash -c 'IFS=$'"'"'\t'"'"' read -r i j <<<"$*"; run_one "$i" "$j"' _ |
  tee /dev/stderr)
fail=$(grep -c '^\[[0-9]*/[0-9]*\] FAIL' <<<"$results")
echo "testfloat summary: $N runs, $fail failing"
[ "$fail" -eq 0 ]
