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
} > "$OUT/network-environment.txt"

tag() { sed "s/^{/{\"exp\":\"$1\",\"rep\":$2,\"variant\":\"$3\",/"; }
mp() { # out exp rep variant n lw a rtt seed [extra...]
  local out=$1 exp=$2 rep=$3 var=$4 n=$5 lw=$6 a=$7 rtt=$8 seed=$9; shift 9
  local line
  line=$(timeout 3600 "$MP" --n "$n" --lw "$lw" --a "$a" --rtt "$rtt" --seed "$seed" --offline mal --mpc fp "$@" 2>>"$OUT/benchmark-stderr.log" | tail -1)
  if [ -n "$line" ]; then echo "$line" | tag "$exp" "$rep" "$var" >> "$OUT/$out.jsonl"
  else echo "{\"exp\":\"$exp\",\"rep\":$rep,\"variant\":\"$var\",\"n\":$n,\"lw\":$lw,\"a\":$a,\"rtt_ms\":$rtt,\"failed\":true}" >> "$OUT/$out.jsonl"; fi
}

# --- W: compact wire format at the key configurations (n = 1024, L_w = 64, RTT 50 ms)
for rep in 1 2 3 4 5; do
  mp compact-encoding W3 $rep v06 1024 64 3 50 $(( 100 + rep )) --wire compact
  mp compact-encoding W5 $rep v06 1024 64 5 50 $(( 200 + rep )) --wire compact
done
for rep in 1 2 3; do mp compact-encoding W9 $rep v06 1024 64 9 50 $(( 300 + rep )) --wire compact; done
# --- B: kernel-paced links at 1 Gbit/s and 100 Mbit/s (n = 1024, L_w = 64, RTT 50 ms)
for rep in 1 2 3; do
  for bw in 1000 100; do
    for a in 3 5 9; do
      mp bandwidth B$a $rep v06 1024 64 $a 50 $(( 400 + 10 * a + rep )) --wire compact --bw $bw
    done
  done
done
# --- P: end-to-end pipeline with the board-bound session (v0.6)
for rep in 1 2 3; do mp sealed-board-pipeline P $rep v06 1024 64 3 50 $(( 850 + rep )) --wire compact --ballots full; done
mp sealed-board-pipeline P 1 v06 256 64 3 0 1056 --wire compact --ballots full
echo "done: $(date -u +%FT%TZ)" >> "$OUT/env.txt"
