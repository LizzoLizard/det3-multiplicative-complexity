import Elim

/-!
# Walsh coefficients of circuit outputs on an affine subspace

`T = {x : val e x = false for all e ∈ eqs}`, direction space `L = {h : dot e.bits h = false}`.
If a circuit with `r` AND gates agrees with `f` on `T` (and `T` is nonempty), then for every `a`

  `2^r * W_T(a) = |L| * zs.sum`, with every `z ∈ zs` in `amplitudes r`
  and `zs.length * |L| ≤ 4^r * #{h ∈ L : h is a linear structure of f on T}`.

This is Det3Five's `weighted` / `unweighted` / `admissible`, summed over a coset instead of the cube.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

def inT (eqs : List (Form n)) (x : W n) : Bool := eqs.all (fun e => !val e x)
def inL (eqs : List (Form n)) (h : W n) : Bool := eqs.all (fun e => !dot n e.bits h)
def ind (b : Bool) : Int := if b then 1 else 0

/-- Restricted Walsh coefficient. -/
def WT (f : W n → Bool) (eqs : List (Form n)) (a : W n) : Int :=
  total n (fun x => ind (inT eqs x) * (sign (f x) * chr a x))
def Lsum (eqs : List (Form n)) (c : W n) : Int := total n (fun h => ind (inL eqs h) * chr c h)
def Lsize (eqs : List (Form n)) : Int := total n (fun h => ind (inL eqs h))

/-- `h` is a linear structure of `f` on `T`. -/
def isLS (f : W n → Bool) (eqs : List (Form n)) (h : W n) : Bool :=
  (worlds n).all (fun x => !inT eqs x || f (add n h x) == f x) ||
  (worlds n).all (fun x => !inT eqs x || f (add n h x) != f x)
def lsCount (f : W n → Bool) (eqs : List (Form n)) : Int :=
  total n (fun h => ind (inL eqs h && isLS f eqs h))

theorem val_shift (e : Form n) (h x : W n) : val e (add n h x) = xor (dot n e.bits h) (val e x) := by
  simp [val, dot_right, Bool.xor_assoc]

theorem inT_shift (eqs : List (Form n)) (x h : W n) (hx : inT eqs x = true) :
    inT eqs (add n h x) = inL eqs h := by
  induction eqs with
  | nil => rfl
  | cons e es ih =>
    simp only [inT, inL, List.all_cons, Bool.and_eq_true] at hx ⊢
    have h1 : val e x = false := by simpa using hx.1
    have h2 := ih (by simpa [inT] using hx.2)
    simp only [inT, inL] at h2
    rw [val_shift, h1, Bool.xor_false, h2]

theorem inL_shift (eqs : List (Form n)) (h0 h : W n) (h0L : inL eqs h0 = true) :
    inL eqs (add n h0 h) = inL eqs h := by
  induction eqs with
  | nil => rfl
  | cons e es ih =>
    simp only [inL, List.all_cons, Bool.and_eq_true] at h0L ⊢
    have h1 : dot n e.bits h0 = false := by simpa using h0L.1
    have h2 := ih (by simpa [inL] using h0L.2)
    simp only [inL] at h2
    rw [dot_right, h1, Bool.false_xor, h2]

theorem chr_add (c d x : W n) : chr (add n c d) x = chr c x * chr d x := by
  simp only [chr, dot_add]; exact signMul _ _

theorem chr_shift (c x h : W n) : chr c (add n x h) = chr c x * chr c h := by
  simp only [chr, dot_right]; exact signMul _ _

theorem Lsum_cases (eqs : List (Form n)) (c : W n) : Lsum eqs c = Lsize eqs ∨ Lsum eqs c = 0 := by
  by_cases hc : ∀ h, inL eqs h = true → dot n c h = false
  · left
    unfold Lsum Lsize
    congr 1; funext h
    cases hh : inL eqs h
    · simp [ind]
    · simp [ind, chr, hc h hh, sign]
  · right
    have ⟨h0, h0L, h0c⟩ : ∃ h0, inL eqs h0 = true ∧ dot n c h0 = true := by
      apply Classical.byContradiction; intro hn
      exact hc (fun h hh => by cases e : dot n c h; rfl; exact absurd ⟨h, hh, e⟩ hn)
    have e := sum_shift n h0 (fun h => ind (inL eqs h) * chr c h)
    have flip (h : W n) : ind (inL eqs (add n h0 h)) * chr c (add n h0 h) = -(ind (inL eqs h) * chr c h) := by
      rw [inL_shift eqs h0 h h0L, chr_shift, show chr c h0 = -1 by simp [chr, h0c, sign]]
      cases ind (inL eqs h) <;> simp [Int.neg_mul, Int.mul_comm, Int.mul_left_comm]
    simp only [flip] at e
    have neg : total n (fun h => -(ind (inL eqs h) * chr c h)) = -total n (fun h => ind (inL eqs h) * chr c h) := by
      have := total_scale n (-1) (fun h => ind (inL eqs h) * chr c h)
      simpa [Int.neg_mul, Int.one_mul] using this
    unfold Lsum; rw [neg] at e; omega

theorem Tsum (eqs : List (Form n)) (x0 : W n) (hx0 : inT eqs x0 = true) (c : W n) :
    total n (fun x => ind (inT eqs x) * chr c x) = chr c x0 * Lsum eqs c := by
  rw [← sum_shift n x0 (fun x => ind (inT eqs x) * chr c x)]
  have pt (h : W n) : ind (inT eqs (add n x0 h)) * chr c (add n x0 h) = chr c x0 * (ind (inL eqs h) * chr c h) := by
    rw [add_comm n x0 h, inT_shift eqs x0 h hx0, add_comm n h x0, chr_shift]
    simp only [Int.mul_comm, Int.mul_left_comm]
  simp only [pt]; rw [total_scale]; rfl

theorem sigma_congr (ts : List α) (f g : α → Int) (h : ∀ t, f t = g t) : sigma ts f = sigma ts g := by
  have : f = g := funext h
  subst this; rfl

theorem sum_map_zero (ts : List α) : (ts.map (fun _ => (0:Int))).sum = 0 := by
  induction ts <;> simp_all

theorem sigma_mul_left (ts : List α) (c : Int) (g : α → Int) :
    sigma ts (fun t => c * g t) = c * sigma ts g := by
  induction ts with
  | nil => simp [sigma]
  | cons t ts ih => simp only [sigma, List.map_cons, List.sum_cons] at ih ⊢; rw [ih, Int.mul_add]

theorem walsh_restricted (C : Circuit n r) (p : Wire n r) (f : W n → Bool) (eqs : List (Form n))
    (hc : ∀ x, inT eqs x = true → p.eval x (C.run x) = f x) (x0 : W n) (hx0 : inT eqs x0 = true) (a : W n) :
    (2:Int)^r * WT f eqs a =
      sigma (expand C p) (fun t => t.2 * (chr (add n t.1 a) x0 * Lsum eqs (add n t.1 a))) := by
  unfold WT
  rw [← total_scale]
  have pt (x : W n) : (2:Int)^r * (ind (inT eqs x) * (sign (f x) * chr a x)) =
      sigma (expand C p) (fun t => t.2 * (ind (inT eqs x) * chr (add n t.1 a) x)) := by
    cases hx : inT eqs x
    · simp [ind, sigma, sum_map_zero]
    · have w := weighted C p x
      rw [hc x hx] at w
      simp only [ind, if_true, Int.one_mul, chr_add]
      have : sigma (expand C p) (fun t => t.2 * (chr t.1 x * chr a x)) =
          sigma (expand C p) (fun t => t.2 * chr t.1 x) * chr a x := by
        simp only [sigma, Int.mul_assoc]
        induction (expand C p) with
        | nil => simp
        | cons t ts ih => simp [List.map_cons, List.sum_cons, ih, Int.add_mul, Int.mul_assoc]
      rw [this, w, Int.mul_assoc]
  simp only [pt]
  rw [sigma_total (expand C p) (fun t x => t.2 * (ind (inT eqs x) * chr (add n t.1 a) x))]
  apply sigma_congr; intro t
  rw [total_scale, Tsum eqs x0 hx0]

theorem pow4_nonneg (r : Nat) : (0:Int) ≤ (4:Int)^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih (by decide)

theorem count_restricted (C : Circuit n r) (p : Wire n r) (f : W n → Bool) (eqs : List (Form n))
    (hc : ∀ x, inT eqs x = true → p.eval x (C.run x) = f x) (a : W n) :
    sigma (expand C p) (fun t => Lsum eqs (add n t.1 a)) ≤ (4:Int)^r * lsCount f eqs := by
  have swap : sigma (expand C p) (fun t => Lsum eqs (add n t.1 a)) =
      total n (fun h => ind (inL eqs h) * chr a h * sigma (expand C p) (fun t => chr t.1 h)) := by
    unfold Lsum
    rw [← sigma_total (expand C p) (fun t h => ind (inL eqs h) * chr (add n t.1 a) h)]
    congr 1; funext h
    have pt (t : Term n) : ind (inL eqs h) * chr (add n t.1 a) h = (ind (inL eqs h) * chr a h) * chr t.1 h := by
      rw [chr_add]; simp only [Int.mul_comm, Int.mul_left_comm]
    rw [sigma_congr _ _ _ pt, sigma_mul_left]
  rw [swap, lsCount, ← total_scale]
  apply total_mono; intro h
  rw [unweighted]
  cases hL : inL eqs h
  · simp [ind]
  · cases hi : invariant C h
    · simp [ind]; exact Int.mul_nonneg (pow4_nonneg r) (by cases isLS f eqs h <;> decide)
    · have ls : isLS f eqs h = true := by
        have shift (x : W n) (hx : inT eqs x = true) : f (add n h x) = xor (dot n p.raw.bits h) (f x) := by
          have hx' : inT eqs (add n h x) = true := by rw [inT_shift eqs x h hx]; exact hL
          rw [← hc _ hx', invariant_run C x h hi, eval_translate, hc x hx]
        unfold isLS
        cases hb : dot n p.raw.bits h
        · apply Bool.or_eq_true_iff.mpr; left
          apply List.all_eq_true.mpr; intro x _
          cases hx : inT eqs x <;> simp [shift x, hx, hb]
        · apply Bool.or_eq_true_iff.mpr; right
          apply List.all_eq_true.mpr; intro x _
          cases hx : inT eqs x <;> simp [shift x, hx, hb]
      simp only [ind, ls, Bool.and_self, if_true, Int.one_mul, if_true]
      have q := pow4_nonneg r
      cases ha : dot n a h <;> cases hb : dot n p.raw.bits h <;> simp [chr, sign, ha, hb] <;> omega

theorem amplitudes_neg (k : Nat) (v : Int) (h : v ∈ amplitudes k) : -v ∈ amplitudes k := by
  induction k generalizing v with
  | zero => simp [amplitudes] at h ⊢; omega
  | succ k ih =>
    simp only [amplitudes, List.mem_cons, List.mem_append, List.mem_map] at h ⊢
    rcases h with ((rfl | hd) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · left; left; left; simp
    · left; right; exact ⟨v, hd, rfl⟩
    · left; left; right; simpa using hw
    · right; exact ⟨-w, ih w hw, by omega⟩

theorem filter_count (ts : List β) (L : β → Int) (S : Int) (hL : ∀ t, L t = S ∨ L t = 0) :
    sigma ts L = ((ts.filter (fun t => L t != 0)).length : Int) * S := by
  induction ts with
  | nil => simp [sigma]
  | cons t ts ih =>
    simp only [sigma, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h0 : L t = 0
    · rw [List.filter_cons_of_neg (by simp [h0]), ih, h0, Int.zero_add]
    · have hS : L t = S := (hL t).resolve_right h0
      rw [List.filter_cons_of_pos (by simp [h0]), List.length_cons, ih, hS]
      push_cast; rw [Int.add_mul, Int.one_mul, Int.add_comm]

theorem filter_weighted (ts : List β) (L g : β → Int) (S : Int) (hL : ∀ t, L t = S ∨ L t = 0) :
    sigma ts (fun t => g t * L t) = S * ((ts.filter (fun t => L t != 0)).map g).sum := by
  induction ts with
  | nil => simp [sigma]
  | cons t ts ih =>
    simp only [sigma, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h0 : L t = 0
    · rw [List.filter_cons_of_neg (by simp [h0]), ih, h0, Int.mul_zero, Int.zero_add]
    · have hS : L t = S := (hL t).resolve_right h0
      rw [List.filter_cons_of_pos (by simp [h0]), List.map_cons, List.sum_cons, ih, hS, Int.mul_add, Int.mul_comm (g t)]

/-- Packaged: the restricted Walsh coefficient is `|L|/2^r` times a short sum of amplitudes. -/
theorem comp_spectrum {f : W n → Bool} {eqs : List (Form n)}
    (hc : Comp n r f (fun x => inT eqs x = true)) (x0 : W n) (hx0 : inT eqs x0 = true) (a : W n) :
    ∃ zs : List Int, (∀ z ∈ zs, z ∈ amplitudes r) ∧
      (zs.length : Int) * Lsize eqs ≤ (4:Int)^r * lsCount f eqs ∧
      (2:Int)^r * WT f eqs a = Lsize eqs * zs.sum := by
  obtain ⟨C, p, hc⟩ := hc
  let L : Term n → Int := fun t => Lsum eqs (add n t.1 a)
  have hL : ∀ t, L t = Lsize eqs ∨ L t = 0 := fun t => Lsum_cases eqs _
  refine ⟨((expand C p).filter (fun t => L t != 0)).map (fun t => t.2 * chr (add n t.1 a) x0), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    have amp := admissible C p t (List.mem_filter.mp ht).1
    unfold chr; cases dot n (add n t.1 a) x0
    · simpa [sign] using amp
    · simpa [sign] using amplitudes_neg r _ amp
  · have cnt := count_restricted C p f eqs hc a
    rw [filter_count (expand C p) L (Lsize eqs) hL] at cnt
    simpa [List.length_map] using cnt
  · rw [walsh_restricted C p f eqs hc x0 hx0 a]
    rw [← filter_weighted (expand C p) L (fun t => t.2 * chr (add n t.1 a) x0) (Lsize eqs) hL]
    apply sigma_congr; intro t; simp only [L, Int.mul_assoc]

end Det3Seven
