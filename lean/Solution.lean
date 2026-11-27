/-
  Solution.lean: proofs of the statements in `Challenge.lean`, and the conditional seven-gate bound.

  The proofs come from `Det3Five.lean`, `Benchmarks.lean` and `Top.lean`. Their definitions are
  written out separately from `ChallengeDefs.lean` (bit vectors there are a different type), so the
  first section translates circuits both ways and shows evaluation agrees.
-/
import ChallengeDefs
import Det3Five
import Benchmarks
import Top

namespace Det3MCChallenge

/-! ## Bridge: the challenge definitions agree with those of `Det3Five` -/

private def toW : (n : Nat) → W n → FrozenShells.W n
  | 0, _ => ()
  | n+1, v => (v.1, toW n v.2)

private def fromW : (n : Nat) → FrozenShells.W n → W n
  | 0, _ => ()
  | n+1, v => (v.1, fromW n v.2)

private theorem toW_fromW : ∀ (n : Nat) (v : FrozenShells.W n), toW n (fromW n v) = v
  | 0, () => rfl
  | n+1, (b, v) => by simp only [toW, fromW, toW_fromW n v]

private theorem dot_eq : ∀ (n : Nat) (u v : W n), dot n u v = FrozenShells.dot n (toW n u) (toW n v)
  | 0, _, _ => rfl
  | n+1, u, v => by simp only [dot, FrozenShells.dot, toW, dot_eq n u.2 v.2]

private def toWire (p : Wire n k) : Det3Five.Wire n k := ⟨⟨toW n p.a, p.c⟩, toW k p.b⟩

private def fromWire (q : Det3Five.Wire n k) : Wire n k :=
  ⟨fromW n q.raw.bits, q.raw.const, fromW k q.taps⟩

private def toCircuit : Circuit n k → Det3Five.Circuit n k
  | .empty => .empty
  | .gate C l r => .gate (toCircuit C) (toWire l) (toWire r)

private def fromCircuit : Det3Five.Circuit n k → Circuit n k
  | .empty => .empty
  | .gate C l r => .gate (fromCircuit C) (fromWire l) (fromWire r)

private theorem eval_to (p : Wire n k) (x : W n) (g : W k) :
    (toWire p).eval (toW n x) (toW k g) = p.eval x g := by
  simp only [Det3Five.Wire.eval, toWire, FrozenShells.val, Wire.eval, dot_eq]

private theorem eval_from (q : Det3Five.Wire n k) (x : W n) (g : W k) :
    (fromWire q).eval x g = q.eval (toW n x) (toW k g) := by
  rw [← eval_to]; simp only [toWire, fromWire, toW_fromW]

private theorem run_to : ∀ (C : Circuit n k) (x : W n), (toCircuit C).run (toW n x) = toW k (C.run x)
  | .empty, _ => rfl
  | .gate C l r, x => by simp only [toCircuit, Det3Five.Circuit.run, Circuit.run, run_to C x, eval_to, toW]

private theorem run_from : ∀ (C : Det3Five.Circuit n k) (x : W n),
    toW k ((fromCircuit C).run x) = C.run (toW n x)
  | .empty, _ => rfl
  | .gate C l r, x => by simp only [fromCircuit, Det3Five.Circuit.run, Circuit.run, toW, eval_from, run_from C x]

private theorem det_eq (x : W 9) : det x = Det3Five.det (toW 9 x) := rfl

/-- A circuit computing `det` here gives one computing `Det3Five.det` with the same gate count. -/
private theorem computes_to {C : Circuit 9 k} {p : Wire 9 k} (h : Computes C p det) (y : FrozenShells.W 9) :
    (toWire p).eval y ((toCircuit C).run y) = Det3Five.det y := by
  rw [← toW_fromW 9 y, run_to, eval_to, h, det_eq]

/-! ## The challenge statements -/

theorem determinant_requires_six : DetNeedsAtLeast 6 :=
  fun _ C p h => Det3Five.determinant_requires_six (toCircuit C) (toWire p) (computes_to h)

theorem determinant_has_eight : DetHasCircuit 8 :=
  ⟨fromCircuit P4Benchmarks.detCircuit8, fromWire (P4Benchmarks.wire 0 7), fun x => by
    rw [eval_from, run_from, P4Benchmarks.det_upper_eight, det_eq]⟩


/-- Seven-gate bound, conditional on the certificate check `certOK B S`. The conclusion is the
    challenge statement `DetNeedsAtLeast 7`; `check_comparator.sh` checks this exact shape. -/
theorem det3_needs_seven (B : Std.HashSet Det3Seven.Key) (S : Std.HashMap Nat (Nat × List Nat))
    (h : Det3Seven.certOK B S = true) : DetNeedsAtLeast 7 :=
  fun _ C p hc => Det3Seven.det3_needs_seven B S h (toCircuit C) (toWire p) (computes_to hc)

end Det3MCChallenge
