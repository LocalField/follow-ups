#!/usr/bin/env bash
# Check the proofs in one folder, or in all of them.
#
#   ./check.sh                      every folder
#   ./check.sh vaught               one folder
#   ./check.sh vaught /path/to/clone  one folder, with a checkout of its library that you have already built
#
# For each folder this fetches the library at the commit named below, builds the one module our files import, and runs Lean
# on each file with an axiom check appended. Needs git and elan. Each library brings its own Mathlib (about 7 GB of disk).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)

# folder | repository | commit | Lake project inside it | module to build
libs='
hirschman-beckner|https://github.com/google-deepmind/formal-papers|6fbdced1be1cb1154052f19f5ca64052e32dc819|.|PaperLib.Analysis.Fourier.SharpHausdorffYoung.OneDimBeckner
vp-vnp|https://github.com/anthropics/formal-math|11b6c7e3c927df2658f513b6b68ea7f8929c62c5|vp-vnp|Paper.Alternative
vaught|https://github.com/MatthewHT/Vaughts-conjecture|7caf260bfc27d6bbb0c4fdc7f3f4072913dc6357|lean|Transfer.Challenge
bombieri-lang|https://github.com/openai/math|d8a83e95f2784780115951f4e26343f0de305676|lean|OAI.NumberTheory.Vojta.Main
connes-embedding|https://github.com/levene-math/connes-embedding-lean|b1c4f746adc45e8a4bf09887d74126b19c2e2871|.|NonmatricialTrace.ConnesChallenge
'
only=${1:-}
given=${2:-}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
seen=0
failed=0

while IFS='|' read -r folder repo commit project module; do
  [ -n "$folder" ] || continue
  if [ -n "$only" ] && [ "$only" != "$folder" ]; then continue; fi
  seen=1
  if [ -n "$given" ]; then
    lib=$(cd "$given" && pwd)
    if [ "$(git -C "$lib" rev-parse HEAD)" != "$commit" ]; then echo "$folder: $lib is not at commit $commit"; exit 1; fi
  else
    lib=$here/.upstream/$folder
    if [ ! -d "$lib/.git" ]; then
      git init -q "$lib"
      git -C "$lib" remote add origin "$repo"
    fi
    git -C "$lib" fetch -q --depth 1 origin "$commit"
    git -C "$lib" checkout -q --detach "$commit"
    (cd "$lib/$project" && lake exe cache get && lake build "$module") </dev/null
  fi
  for f in "$here/$folder"/*.lean; do
    name=$folder/$(basename "$f")
    cat "$f" "$here/audit.lean" > "$tmp/check.lean"
    if (cd "$lib/$project" && lake env lean "$tmp/check.lean") </dev/null > "$tmp/log" 2>&1 &&
       grep -q 'AUDIT PASSED' "$tmp/log" && ! grep -q "declaration uses" "$tmp/log"; then
      echo "ok      $name  ($(grep -o 'PASSED: .*' "$tmp/log" | cut -d' ' -f2-))"
    else
      echo "FAILED  $name"
      cat "$tmp/log"
      failed=1
    fi
  done
done <<< "$libs"

if [ "$seen" = 0 ]; then echo "no folder named $only"; exit 1; fi
exit "$failed"
