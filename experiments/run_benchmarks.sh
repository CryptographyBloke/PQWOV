#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

root=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:?Usage: bash experiments/run_benchmarks.sh NEW_OUTPUT_DIR}")
mkdir -- "$out"
work=$(mktemp -d)
for matrix in session network; do
    checkout="$work/$matrix"
    mkdir -- "$checkout"
    tar -xzf "$root/sources/$matrix-prototype.tar.gz" -C "$checkout"
    bash "$root/run_${matrix}_matrix.sh" "$checkout" "$out"
done
printf 'Benchmark records saved to %s\n' "$out"
