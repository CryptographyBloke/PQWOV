#!/usr/bin/env bash
# Run the fixed benchmark matrix with the corresponding source snapshot.
set -euo pipefail
ROOT=$(realpath "$1")
OUT=$(realpath "$2")
MP="$ROOT/prototype/target/release/mpnode"
B2="$ROOT/prototype/target/release/bench2"
(cd "$ROOT/prototype" && cargo build --locked --release)
{
    date -u +%FT%TZ
    rustc --version
    cargo --version
    uname -r
    lscpu
    free -b
} > "$OUT/session-environment.txt"

tag() { sed "s/^{/{\"exp\":\"$1\",\"rep\":$2,\"variant\":\"$3\",/"; }
flags() { case "$1" in v05) echo "--mpc fp";; v05ext) echo "--mpc ext";; v04) echo "--mpc ext --profile v04";; esac; }
mp() { # exp rep variant n lw a rtt seed [extra...]
  local exp=$1 rep=$2 var=$3 n=$4 lw=$5 a=$6 rtt=$7 seed=$8; shift 8
  local line
  line=$(timeout 3600 "$MP" --n "$n" --lw "$lw" --a "$a" --rtt "$rtt" --seed "$seed" --offline mal $(flags "$var") "$@" 2>>"$OUT/benchmark-stderr.log" | tail -1)
  if [ -n "$line" ]; then echo "$line" | tag "$exp" "$rep" "$var"; else echo "{\"exp\":\"$exp\",\"rep\":$rep,\"variant\":\"$var\",\"n\":$n,\"lw\":$lw,\"a\":$a,\"rtt_ms\":$rtt,\"failed\":true}"; fi
}

# --- E3 single ballot (single core) and E5 B3b component, E1 dealer sessions (single process)
for rep in 1 2 3 4 5; do for lw in 8 64 256; do
  "$B2" --ballotfull 1024:$lw:20 --seed $(( 900 + lw + rep )) --threads 3 | tag E3 $rep v05 >> "$OUT/ballot-proofs.jsonl"
done; done
for a in 3 5 9; do for lw in 8 64 256; do
  "$B2" --rshare 1024:$lw:$a --seed $(( 300 + a + lw )) | tag E5 1 v05 >> "$OUT/input-consistency-proofs.jsonl"
  "$B2" --pa 1024:$lw:$a:W:ripple --seed $(( 1000 + a + lw )) --mpc fp | tag E1 1 v05 >> "$OUT/dealer-sessions.jsonl"
  "$B2" --pa 1024:$lw:$a:W:ripple --seed $(( 1000 + a + lw )) | tag E1 1 v05ext >> "$OUT/dealer-sessions.jsonl"
done; done
# --- G: full grid, v0.5, RTT 0 (single runs)
for a in 3 5 9; do for n in 8 64 256 1024; do for lw in 8 64 256; do
  mp G 1 v05 $n $lw $a 0 $(( 10 + n + lw + a )) >> "$OUT/trustee-sessions.jsonl"
done; done; done
# --- K: key configurations, 5 repetitions, three variants
for rep in 1 2 3 4 5; do
  for var in v05 v05ext v04; do
    mp K3 $rep $var 1024 64 3 50 $(( 100 + rep )) >> "$OUT/trustee-sessions.jsonl"
    mp K5 $rep $var 1024 64 5 50 $(( 200 + rep )) >> "$OUT/trustee-sessions.jsonl"
  done
  mp K9 $rep v05 1024 64 9 50 $(( 300 + rep )) >> "$OUT/trustee-sessions.jsonl"
  mp K3w $rep v05 1024 256 3 50 $(( 400 + rep )) >> "$OUT/trustee-sessions.jsonl"
  mp K0 $rep v05 1024 64 3 0 $(( 500 + rep )) >> "$OUT/trustee-sessions.jsonl"
done
for rep in 1 2; do
  mp K9 $rep v05ext 1024 64 9 50 $(( 300 + rep )) >> "$OUT/trustee-sessions.jsonl"
  mp K9 $rep v04 1024 64 9 50 $(( 300 + rep )) >> "$OUT/trustee-sessions.jsonl"
done
# --- R: RTT sweep (n = 1024, L_w = 64), v0.5
for a in 3 5 9; do for rtt in 0 20 100; do
  mp R 1 v05 1024 64 $a $rtt $(( 600 + a + rtt )) >> "$OUT/trustee-sessions.jsonl"
done; done
# --- Q: QROM-strict proof repetitions (l = 19), v0.5
for rep in 1 2 3; do mp Q $rep v05 1024 64 3 50 $(( 700 + rep )) --pokell 19 >> "$OUT/trustee-sessions.jsonl"; done
mp Q 1 v05 1024 64 9 50 791 --pokell 19 >> "$OUT/trustee-sessions.jsonl"
# --- P: end-to-end pipeline (registration -> proof-carrying ballots -> admission -> seal -> audit -> session)
for n in 64 256; do
  timeout 3600 "$MP" --n $n --lw 64 --a 3 --rtt 0 --seed $(( 800 + n )) --offline mal --mpc fp --ballots full 2>>"$OUT/benchmark-stderr.log" | tail -1 | tag P 1 v05 >> "$OUT/baseline-pipeline.jsonl"
done
for rep in 1 2 3; do
  timeout 3600 "$MP" --n 1024 --lw 64 --a 3 --rtt 50 --seed $(( 850 + rep )) --offline mal --mpc fp --ballots full 2>>"$OUT/benchmark-stderr.log" | tail -1 | tag P $rep v05 >> "$OUT/baseline-pipeline.jsonl"
done
timeout 3600 "$MP" --n 1024 --lw 64 --a 5 --rtt 50 --seed 861 --offline mal --mpc fp --ballots full 2>>"$OUT/benchmark-stderr.log" | tail -1 | tag P 1 v05 >> "$OUT/baseline-pipeline.jsonl"
echo "done: $(date -u +%FT%TZ)" >> "$OUT/env.txt"
