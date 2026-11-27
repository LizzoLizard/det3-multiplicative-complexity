import Det3Five

namespace P4NearMiss
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

def distance (f g : W n → Bool) : Int := total n (fun x => if f x = g x then 0 else 1)
def coefficient (f : W n → Bool) (a : W n) := total n (fun x => sign (xor (f x) (dot n a x)))

theorem coefficient_zero (f : W n → Bool) : coefficient f (zero n) = total n (fun x => sign (f x)) := by
  simp [coefficient, dot_zero]

theorem distance_symm (f g : W n → Bool) : distance f g = distance g f := by
  simp [distance, eq_comm]

theorem coefficient_difference (f g : W n → Bool) (a : W n) :
    coefficient f a - coefficient g a ≤ 2*distance f g := by
  unfold coefficient distance
  rw [← total_sub, ← total_scale]
  apply total_mono
  intro x
  cases e : f x <;> cases d : g x <;> cases b : dot n a x <;> decide

def axes := (List.range 9).map fun i => word 9 (2^i)
theorem axis_for (h : W 9) (hn : h ≠ zero 9) : ∃ a ∈ axes, dot 9 a h = true := by
  have test : (worlds 9).all (fun v => decide (v = zero 9) || axes.any (fun a => dot 9 a v)) = true := by
    decide +kernel
  simpa [hn] using (List.all_eq_true.mp test h (all_worlds 9 h))

theorem axis_coefficient (a : W 9) (ha : a ∈ axes) : coefficient det a = 48 := by
  have test : axes.all (fun v => decide (coefficient det v = 48)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test a ha)

theorem flip_zero (f : W n → Bool) (h : W n)
    (hflip : ∀ x, f (add n h x) = !(f x)) : total n (fun x => sign (f x)) = 0 := by
  have neg (b : Bool) : sign (!b) = -sign b := by cases b <;> decide
  have e := sum_shift n h (fun x => sign (f x))
  simp only [hflip, neg, twice_total] at e
  omega

theorem five_distance (C : Circuit 9 5) (p : Wire 9 5) :
    8 ≤ distance det (fun x => p.eval x (C.run x)) := by
  let f := fun x => p.eval x (C.run x)
  change 8 ≤ distance det f
  by_cases close : distance det f < 8
  · have lo := coefficient_difference det f (zero 9)
    have hi := coefficient_difference f det (zero 9)
    rw [distance_symm f det] at hi
    simp only [coefficient_zero, det_bias] at lo hi
    have full (h : W 9) (ih : invariant C h = true) : h = zero 9 := by
      by_cases hz : h = zero 9
      · exact hz
      have transport (x : W 9) : f (add 9 h x) = xor (dot 9 p.raw.bits h) (f x) := by
        simp only [f, invariant_run C _ _ ih, eval_translate]
      cases eb : dot 9 p.raw.bits h with
      | true =>
        have e := flip_zero f h (fun x => by simp [transport, eb])
        omega
      | false =>
        obtain ⟨a, ha, d⟩ := axis_for h hz
        have e : coefficient f a = 0 := flip_zero (fun x => xor (f x) (dot 9 a x)) h (by
          intro x; dsimp only; rw [transport, dot_right, d, eb]
          cases f x <;> cases dot 9 a x <;> rfl)
        have bound := coefficient_difference det f a
        rw [axis_coefficient a ha, e] at bound
        omega
    obtain ⟨u,hu,v,hv,hb⟩ := five_bias C p full
    change total 9 (fun x => sign (f x)) = 16 * (u+v) at hb
    exact False.elim (no_eleven u v hu hv (by omega))
  · omega

theorem distance_at_least_eight (C : Circuit 9 k) (p : Wire 9 k) (low : k ≤ 5) :
    8 ≤ distance det (fun x => p.eval x (C.run x)) := by
  obtain ⟨D,q,hq⟩ := pad C p low
  simpa only [hq] using five_distance D q

#print axioms distance_at_least_eight
end P4NearMiss
