#!/bin/sh
# Kernel replay of everything in this repository (Lean 4.15.0, no Mathlib). Stops at the first failure.
#   ./verify.sh        checksums, token scan, compile every Lean file, comparator, print axioms
#   ./verify.sh --run  also compile the certificate checker natively and evaluate certOK B S
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"

echo "== Lean version"
lean --version | grep -q "version 4.15.0" || { echo "need Lean 4.15.0"; exit 1; }
lean --version

echo "== SHA-256 sums of lean/"
if command -v sha256sum >/dev/null; then (cd lean && sha256sum -c --quiet SHA256SUMS)
else (cd lean && shasum -a 256 -c --quiet SHA256SUMS); fi
echo ok

# Library (background), five-gate files, six-gate proof, and the (untrusted) certificate producer.
modules="FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Open4_MC_Circuits
  Det3Five NearMiss Benchmarks
  Elim WalshOn Pull Table Checker TableProofs Lip WalshCheck VerifySound Wires Top
  Produce RunCert ChallengeDefs Challenge Solution"
proof="Det3Five NearMiss Elim WalshOn Pull Table Checker TableProofs Lip WalshCheck VerifySound Wires Top ChallengeDefs Solution"

echo "== no sorry / admit / axiom / native_decide / implemented_by / extern in the proof files"
for m in $proof; do
  if grep -nE '\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b' "lean/$m.lean"; then
    echo "forbidden token in lean/$m.lean"; exit 1
  fi
done
echo ok

echo "== compiling"
for m in $modules; do
  start=$(date +%s)
  (cd lean && lean -o "$build/$m.olean" "$m.lean") > "$build/$m.log" 2>&1 || { cat "$build/$m.log"; exit 1; }
  grep "depends on axioms" "$build/$m.log" || true
  echo "  $m.lean  $(( $(date +%s) - start ))s"
done

echo "== comparator: Solution proves exactly the statements of Challenge (lean/config.json)"
lean/check_comparator.sh

echo "== main theorem"
cat > "$build/Axioms.lean" <<'LEAN'
import Top
#check @Det3Seven.det3_needs_seven
#print axioms Det3Seven.det3_needs_seven
LEAN
out=$(lean "$build/Axioms.lean")
echo "$out"
echo "$out" | grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || { echo "unexpected axioms"; exit 1; }

if [ "${1:-}" = "--run" ]; then
  echo "== evaluating the hypothesis certOK B S natively"
  bin=$("$here/tools/native.sh" | tail -1)
  "$bin" | tee "$build/runcert.log"
  if grep -q ": false" "$build/runcert.log"; then echo "certOK FAILED"; exit 1; fi
  echo "certOK B S = true"
fi
echo "== all checks passed"
