#!/bin/bash
# Acceptance check of a run. The stage (problem, spec, or proof) is read from
# scripts/stage. Frozen files are compared with the hashes in scripts/frozen.sha256.
set -uo pipefail
cd "$(dirname "$0")/.."
fail() { echo "CHECK FAILED: $1"; exit 1; }
stage=$(cat scripts/stage)
if [ -s scripts/frozen.sha256 ]; then
  sha256sum --quiet -c scripts/frozen.sha256 || fail "a frozen file was modified"
fi
if [ "$stage" = problem ]; then
  grep -E '^\s*import ' Problem.lean | grep -v -E '^\s*import (Mathlib|Batteries|Aesop|Qq)(\.|\s|$)' \
    && fail "Problem.lean must import Mathlib only"
fi
lake build 2>&1 | tail -30
[ "${PIPESTATUS[0]}" -eq 0 ] || fail "lake build did not succeed"
case $stage in problem) f=CheckProblem;; spec) f=CheckSpec;; proof) f=CheckProof;; *) fail "unknown stage";; esac
out=$(lake env lean scripts/$f.lean 2>&1) || { echo "$out"; fail "a required declaration is missing, has the wrong type, or is noncomputable"; }
echo "$out"
flat=$(echo "$out" | tr '\n' ' ')
case "$flat" in *sorryAx*) fail "sorry is used";; esac
bad=$(echo "$flat" | grep -o '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' | tr -d ' ' \
      | grep -v -x -E 'propext|Classical\.choice|Quot\.sound' | grep -v '^$' || true)
[ -z "$bad" ] || fail "non-standard axioms: $bad"
# The compiled code of the statement files must be their definitions: no
# declaration of Problem or Spec is external, implemented by another, or opaque
# (scripts/CompiledAsDefined.lean).
mods="import Problem"; [ "$stage" = problem ] || mods="$mods"$'\n'"import Spec"
ext=$({ echo "$mods"; cat scripts/CompiledAsDefined.lean; } | lake env lean --stdin 2>&1)
echo "$ext" | grep -q '^EXTERNAL DONE$' || { echo "$ext" | tail -5; fail "the check of external definitions did not run"; }
flags=$(echo "$ext" | awk -F'\t' '$1 == "EXTERNAL" { print "  " $2 ": " $3 }')
[ -z "$flags" ] || { echo "$flags"; fail "a declaration of the statement files has compiled code that is not its definition"; }
if [ "$stage" = spec ] && [ -f scripts/CheckClaim.lean ]; then
  # The dictated claim names declarations of the library, not of the
  # statement file (scripts/CheckClaim.lean).
  origin=$(lake env lean scripts/CheckClaim.lean 2>&1)
  { echo "$origin" | grep -q '^CLAIM OK' && ! echo "$origin" | grep -q 'error'; } \
    || { echo "$origin" | tail -5; fail "the claim does not resolve to declarations of the library"; }
fi
if [ "$stage" = spec ] && [ -f scripts/CodingLint.lean ]; then
  # Lint of the encoder and of the decoder (rules at the top of
  # scripts/CodingLint.lean): no flag on a side that the statement needs.
  # For a class within polynomial time, scripts/lint-sides also names the
  # sides that have to run in logarithmic space (space-dec, space-enc): the
  # stricter mode of the linter is then on, and its flags (kind `space`)
  # count on those sides only.
  if grep -q space scripts/lint-sides; then export CODING_LINT_SPACE=1; fi
  lint=$(lake env lean scripts/CodingLint.lean 2>&1)
  echo "$lint" | grep -q '^LINT DONE$' || { echo "$lint" | tail -20; fail "the lint of the encoder and of the decoder did not run"; }
  flags=$(echo "$lint" | awk -F'\t' -v sides="$(cat scripts/lint-sides)" \
    '$1 == "FLAG" && (($2 == "dec" && sides ~ /(^| )dec/ && ($4 != "space" || sides ~ /space-dec/))
                   || ($2 != "dec" && sides ~ /(^| )enc/ && ($4 != "space" || sides ~ /space-enc/))) {
       print "  " ($2 == "dec" ? "decoder" : "encoder") ": " $4 " in " $3 ($5 != "" ? " (" $5 ")" : "") }' | sort -u)
  [ -z "$flags" ] || { echo "$flags"; fail "the lint flags the encoder or the decoder"; }
fi
if [ "$stage" = spec ] && [ -f scripts/EncodingLint.lean ]; then
  # Lint of the encoding of the machine setting (rules at the top of
  # scripts/EncodingLint.lean): either it only writes the instance down, or the
  # statement gives a decoder, and the sides that the statement needs pass the
  # lint of running time (scripts/EncodingTimeLint.lean).
  lint=$(lake env lean scripts/EncodingLint.lean 2>&1)
  echo "$lint" | grep -q '^LINT DONE$' || { echo "$lint" | tail -20; fail "the lint of the encoding did not run"; }
  flags=$(echo "$lint" | awk -F'\t' '$1 == "FLAG" { print "  " $3 " in " $2 ": " $4 }' | sort -u)
  if [ -n "$flags" ]; then
    dec=$(lake env lean scripts/CheckDecoder.lean 2>&1) || { echo "$flags"; echo "$dec" | tail -5
      fail "the encoding does more than write the instance down, and the statement has no decoder Spec.dec with Spec.dec_enc"; }
    echo "$dec"
    bad=$(echo "$dec" | tr '\n' ' ' | grep -o '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' | tr -d ' ' \
          | grep -v -x -E 'propext|Classical\.choice|Quot\.sound' | grep -v '^$' || true)
    [ -z "$bad" ] || fail "non-standard axioms: $bad"
    # (the stricter mode for logarithmic space, as with logic above)
    if grep -q space scripts/lint-sides; then export CODING_LINT_SPACE=1; fi
    lint=$(lake env lean scripts/EncodingTimeLint.lean 2>&1)
    echo "$lint" | grep -q '^LINT DONE$' || { echo "$lint" | tail -20; fail "the lint of the encoder and of the decoder did not run"; }
    flags=$(echo "$lint" | awk -F'\t' -v sides="$(cat scripts/lint-sides)" \
      '$1 == "FLAG" && (($2 == "dec" && sides ~ /(^| )dec/ && ($4 != "space" || sides ~ /space-dec/))
                     || ($2 != "dec" && sides ~ /(^| )enc/ && ($4 != "space" || sides ~ /space-enc/))) {
         print "  " ($2 == "dec" ? "decoder" : "encoder") ": " $4 " in " $3 ($5 != "" ? " (" $5 ")" : "") }' | sort -u)
    [ -z "$flags" ] || { echo "$flags"; fail "the lint flags the encoder or the decoder"; }
  fi
fi
echo "CHECK PASSED"
