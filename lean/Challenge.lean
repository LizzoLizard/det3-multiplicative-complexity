/-
  Challenge.lean: the statements that `Solution.lean` proves, with `sorry` as placeholder.

  Imports only `ChallengeDefs`. The comparator check (`config.json`, `check_comparator.sh`)
  confirms that `Solution.lean` proves exactly these statements, over the same definitions,
  using only the axioms `propext`, `Classical.choice` and `Quot.sound`.

  The seven-gate bound is conditional on a computation, so it cannot be stated here without the
  checker's code. `Solution.lean` proves it as

    theorem det3_needs_seven (B S) (h : Det3Seven.certOK B S = true) : DetNeedsAtLeast 7

  with the conclusion `DetNeedsAtLeast 7` from `ChallengeDefs.lean`. The comparator also checks
  that exact shape. A reader does not need to know what `certOK` computes: the theorem holds for
  every `B`, `S` that pass it, and `lake exe runcert` shows that the produced `B`, `S` do.
-/
import ChallengeDefs

namespace Det3MCChallenge

/-- Every XOR-AND circuit computing the 3×3 determinant over GF(2) has at least 6 AND gates. -/
theorem determinant_requires_six : DetNeedsAtLeast 6 := sorry

/-- Some XOR-AND circuit with 8 AND gates computes the 3×3 determinant over GF(2). -/
theorem determinant_has_eight : DetHasCircuit 8 := sorry

end Det3MCChallenge
