import Table

/-! The one slow kernel computation: the Lipschitz property of `lowTerms` on its window (`k ≤ 5`). -/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

def ampList (k : Nat) : List Int := 0 :: (List.range (k+1)).flatMap fun i => [(2:Int)^i, -(2:Int)^i]

/-- `lowTerms k` grows by at most one per added amplitude, on the window where it is not `0`. -/
def lipCheck (k : Nat) : Bool :=
  let R := 2^(k+3) + 2^k
  (List.range (2*R+1)).all fun i => (ampList k).all fun z =>
    lowTerms k (z + ((i:Int) - R)) ≤ lowTerms k ((i:Int) - R) + 1

set_option maxHeartbeats 0 in
theorem lipCheck_ok (k : Nat) (h1 : 1 ≤ k) (h6 : k ≤ 5) : lipCheck k = true := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Det3Seven
