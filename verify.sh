#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
threads="${THREADS:-8}"
lean --version
for f in Proof Solver Engine; do
    lean -o "$f.olean" -c "$f.c" "$f.lean"
    leanc -DLEAN_EXPORTING -O3 -fPIC -c "$f.c" -o "$f.o"
done
leanc -shared -O3 Proof.o Solver.o Engine.o -o Engine.so
for f in Outcomes Standings Sound Result; do
    lean -o "$f.olean" "$f.lean"
done
lean -j"$threads" --plugin=./Engine.so Smoke.lean
if [[ "${1:-}" == "smoke" ]]; then
    echo "Only the small numerical check was requested."
    exit 0
fi
lean -j"$threads" --plugin=./Engine.so -o Bridge.olean Bridge.lean
lean -j"$threads" --plugin=./Engine.so -o Exact.olean Exact.lean
lean -o Final.olean Final.lean
