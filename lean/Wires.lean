import Checker

/-!
# Wire algebra for the top level

Linear parts of wires (`vec`), how substitution and pullback act on them (`vS`, `vP`), additivity,
and the rebasing identity for a product of two affine combinations of `V1, V2`.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

theorem add_comm' (n : Nat) (a b : W n) : add n a b = add n b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [add, ih, Bool.xor_comm]

theorem add_assoc' (n : Nat) (a b c : W n) : add n (add n a b) c = add n a (add n b c) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [add, ih, Bool.xor_assoc]

theorem add_zero_right' (n : Nat) (a : W n) : add n a (zero n) = a := by
  rw [add_comm', add_zero_left]

instance addAssoc (n : Nat) : Std.Associative (add n) := ⟨add_assoc' n⟩
instance addComm (n : Nat) : Std.Commutative (add n) := ⟨add_comm' n⟩

theorem cond_add (t : Bool) (b a : W n) : (if t then add n b a else b) = add n b (if t then a else zero n) := by
  cases t <;> simp [add_zero_right']

theorem cond_xor (s t : Bool) (a : W n) :
    (if xor s t then a else zero n) = add n (if s then a else zero n) (if t then a else zero n) := by
  cases s <;> cases t <;> simp [add_zero_left, add_zero_right', add_self]

theorem pull_zero (M : Mat m n) : M.pull (zero n) = zero m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Mat.pull, ih, dot_zero]; rfl

theorem wLast_zero (k : Nat) : wLast k (zero (k+1)) = false := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem pull_add (M : Mat m n) (a b : W n) : M.pull (add n a b) = add m (M.pull a) (M.pull b) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Mat.pull, add, dot_add, ih]

theorem wLast_add (k : Nat) (a b : W (k+1)) : wLast k (add (k+1) a b) = xor (wLast k a) (wLast k b) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih a.2 b.2

theorem wInit_add (k : Nat) (a b : W (k+1)) : wInit k (add (k+1) a b) = add k (wInit k a) (wInit k b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (_, wInit k (add (k+1) a.2 b.2)) = (_, add k (wInit k a.2) (wInit k b.2)); rw [ih]; rfl

/-! ## Linear parts -/

def vec (w : Wire n k) : W n × W k := (w.raw.bits, w.taps)
def vadd' (u v : W n × W k) : W n × W k := (add n u.1 v.1, add k u.2 v.2)
def vS (a : W n) (v : W n × W (k+1)) : W n × W k := (if wLast k v.2 then add n v.1 a else v.1, wInit k v.2)
def vP (φ : Aff m n) (v : W n × W k) : W m × W k := (φ.2.pull v.1, v.2)

theorem vec_subst (w : Wire n (k+1)) (α : Form n) : vec (w.subst α) = vS α.bits (vec w) := by
  simp only [vec, vS, Wire.subst]; split <;> rfl

theorem vec_pullW (w : Wire n k) (φ : Aff m n) : vec (w.pullW φ) = vP φ (vec w) := rfl

theorem vS_add (a : W n) (u v : W n × W (k+1)) : vS a (vadd' u v) = vadd' (vS a u) (vS a v) := by
  simp only [vS, vadd', wLast_add, wInit_add, cond_add, cond_xor]
  congr 1; ac_rfl

theorem vP_add (φ : Aff m n) (u v : W n × W k) : vP φ (vadd' u v) = vadd' (vP φ u) (vP φ v) := by
  simp [vP, vadd', pull_add]

theorem vec_wireOf (u : Vec j) : vec (wireOf u) = u := rfl

theorem vadd_eq (u v : Vec j) : vadd u v = vadd' u v := rfl

/-- `lin1` and `lin2` in vector form. -/
theorem lin1_eq (c : Cell 8) (u : Vec 1) : lin1 c u = (vP c.φ (vS c.G.bits u)).1 := by
  show (vec (((wireOf u).subst c.G).pullW c.φ)).1 = _
  rw [vec_pullW, vec_subst, vec_wireOf]

theorem lin2_eq (c : Cell 8) (d : Cell 7) (w : Vec 2) :
    lin2 c d w = (vP d.φ (vS d.G.bits (vP c.φ (vS c.G.bits w)))).1 := by
  show (vec (((((wireOf w).subst c.G).pullW c.φ).subst d.G).pullW d.φ)).1 = _
  rw [vec_pullW, vec_subst, vec_pullW, vec_subst, vec_wireOf]

theorem lin1_add (c : Cell 8) (u v : Vec 1) : lin1 c (vadd u v) = add 8 (lin1 c u) (lin1 c v) := by
  simp only [lin1_eq, vadd_eq, vS_add, vP_add]; rfl

theorem lin2_add (c : Cell 8) (d : Cell 7) (u v : Vec 2) :
    lin2 c d (vadd u v) = add 7 (lin2 c d u) (lin2 c d v) := by
  simp only [lin2_eq, vadd_eq, vS_add, vP_add]; rfl

theorem lin1_zero (c : Cell 8) : lin1 c (zero 9, zero 1) = zero 8 := by
  rw [lin1_eq]; simp only [vS, vP, wLast_zero 0]; exact pull_zero _

/-! ## Adjusting a wire for a gate equal to `G + β` -/

def adjW (β : Form n) (w : Wire n (k+1)) : Wire n (k+1) :=
  ⟨if wLast k w.taps then plus w.raw β else w.raw, w.taps⟩
def adjV (a : W n) (v : W n × W (k+1)) : W n × W (k+1) := (if wLast k v.2 then add n v.1 a else v.1, v.2)

theorem vec_adjW (β : Form n) (w : Wire n (k+1)) : vec (adjW β w) = adjV β.bits (vec w) := by
  simp only [vec, adjW, adjV]; split <;> rfl

theorem vS_plus (G β : Form n) (v : W n × W (k+1)) : vS (plus G β).bits v = vS G.bits (adjV β.bits v) := by
  simp only [vS, adjV, plus]; split
  · rw [add_comm' n G.bits, ← add_assoc']
  · rfl

theorem adjV_add (a : W n) (u v : W n × W (k+1)) : adjV a (vadd' u v) = vadd' (adjV a u) (adjV a v) := by
  simp only [adjV, vadd', wLast_add, cond_add, cond_xor]
  congr 1; ac_rfl

/-- Evaluation of a one-tap wire whose tapped gate is `val G x ⊕ val β x`. -/
theorem eval_adj1 (w : Wire n 1) (G β : Form n) (x : W n) :
    w.eval x (xor (val G x) (val β x), ()) = (adjW β w).eval x (val G x, ()) := by
  simp only [Wire.eval, adjW, wLast, dot]
  by_cases h : w.taps.1 = true
  · simp [h, val_plus, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  · simp at h; simp [h]

/-- Value at `y` of the raw form of `(w.subst G).pullW φ` for a one-tap wire. -/
theorem pipe1_val (w : Wire n 1) (G : Form n) (φ : Aff m n) (y : W m) :
    val ((w.subst G).pullW φ).raw y = w.eval (φ.app y) (val G (φ.app y), ()) := by
  have := pullW_eval φ (w.subst G) y ()
  rw [wire0_eval] at this; rw [this]
  exact subst_eval w G (φ.app y) (val G (φ.app y), ()) rfl

/-! ## Circuits on cells -/

theorem firstWires_pullC (C : Circuit n (k+1)) (φ : Aff m n) :
    firstWires (C.pullC φ) = ((firstWires C).1.pullW φ, (firstWires C).2.pullW φ) := by
  induction k with
  | zero => match C with | .gate _ _ _ => rfl
  | succ k ih => match C with | .gate C _ _ => exact ih C

theorem secondWires_pullC (C : Circuit n (k+2)) (φ : Aff m n) :
    secondWires (C.pullC φ) = ((secondWires C).1.pullW φ, (secondWires C).2.pullW φ) := by
  induction k with
  | zero => match C with | .gate (.gate _ _ _) _ _ => rfl
  | succ k ih => match C with | .gate C _ _ => exact ih C

theorem elim_pull_run {f : W n → Bool} (C : Circuit n (k+1)) (p : Wire n (k+1))
    (hc : ∀ x, p.eval x (C.run x) = f x) (α : Form n) (T : W n → Prop)
    (hα : ∀ x, T x → first C x = val α x) (φ : Aff m n) (hT : ∀ y, T (φ.app y)) (y : W m) :
    ((p.subst α).pullW φ).eval y (((elim C α).pullC φ).run y) = f (φ.app y) := by
  rw [pullW_eval, pullC_run]
  have h := hα _ (hT y)
  have hl : wLast k (C.run (φ.app y)) = val α (φ.app y) := by rw [last_run]; exact h
  rw [elim_run C α _ h, subst_eval p α _ _ hl]; exact hc _

/-! ## Rebasing a product -/

def comb (c : Bool × Bool) (u1 u2 : W n × W k) : W n × W k :=
  vadd' (if c.1 then u1 else (zero n, zero k)) (if c.2 then u2 else (zero n, zero k))

def coef [DecidableEq (W n × W k)] (u1 u2 a : W n × W k) : Bool × Bool :=
  if a = u1 then (true, false) else if a = u2 then (false, true) else (true, true)

def vtriple (u1 u2 : W n × W k) : List (W n × W k) := [u1, u2, vadd' u1 u2]

theorem vadd_zero_left (u : W n × W k) : vadd' (zero n, zero k) u = u := by
  simp [vadd', add_zero_left]

theorem vadd_zero_right (u : W n × W k) : vadd' u (zero n, zero k) = u := by
  simp [vadd', add_zero_right']

theorem comb_coef (u1 u2 a : W n × W k) (h : a ∈ vtriple u1 u2) : comb (coef u1 u2 a) u1 u2 = a := by
  simp only [vtriple, List.mem_cons, List.mem_nil_iff, or_false] at h
  unfold coef
  by_cases h1 : a = u1
  · simp [h1, comb, vadd_zero_right]
  · by_cases h2 : a = u2
    · subst h2; simp [h1, comb, vadd_zero_left]
    · rcases h with rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · simp [h1, h2, comb]

theorem coef_ne (u1 u2 a b : W n × W k) (ha : a ∈ vtriple u1 u2) (hb : b ∈ vtriple u1 u2) (hne : a ≠ b) :
    coef u1 u2 a ≠ coef u1 u2 b := by
  intro h; apply hne; rw [← comb_coef u1 u2 a ha, ← comb_coef u1 u2 b hb, h]

theorem coef_nz (u1 u2 a : W n × W k) : coef u1 u2 a ≠ (false, false) := by
  unfold coef; split
  · simp
  · split <;> simp

/-- Linear value of a vector: `x·u.1 ⊕ g·u.2`. -/
def veval (u : W n × W k) (x : W n) (g : W k) : Bool := xor (dot n u.1 x) (dot k u.2 g)

theorem veval_add (u v : W n × W k) (x : W n) (g : W k) :
    veval (vadd' u v) x g = xor (veval u x g) (veval v x g) := by
  simp only [veval, vadd', dot_add]
  cases dot n u.1 x <;> cases dot n v.1 x <;> cases dot k u.2 g <;> cases dot k v.2 g <;> rfl

theorem veval_zero (x : W n) (g : W k) : veval (zero n, zero k) x g = false := by
  simp [veval, dot_zero]

theorem veval_comb (c : Bool × Bool) (u1 u2 : W n × W k) (x : W n) (g : W k) :
    veval (comb c u1 u2) x g = xor (c.1 && veval u1 x g) (c.2 && veval u2 x g) := by
  simp only [comb, veval_add]; cases c.1 <;> cases c.2 <;> simp [veval_zero]

theorem eval_veval (w : Wire n k) (x : W n) (g : W k) : w.eval x g = xor (veval (vec w) x g) w.raw.const := by
  simp only [Wire.eval, val, veval, vec]
  cases dot n w.raw.bits x <;> cases w.raw.const <;> cases dot k w.taps g <;> rfl

theorem rebase_bool (a1 a2 b1 b2 ka kb v1 v2 : Bool) (h : xor (a1 && b2) (a2 && b1) = true) :
    (xor (xor (a1 && v1) (a2 && v2)) ka && xor (xor (b1 && v1) (b2 && v2)) kb) =
      xor (v1 && v2) (xor (xor ((xor (xor (a1 && b1) (kb && a1)) (ka && b1)) && v1)
        ((xor (xor (a2 && b2) (kb && a2)) (ka && b2)) && v2)) (ka && kb)) := by
  revert h; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases ka <;> cases kb <;> cases v1 <;>
    cases v2 <;> decide

theorem det_of_distinct (c d : Bool × Bool) (hc : c ≠ (false, false)) (hd : d ≠ (false, false)) (h : c ≠ d) :
    xor (c.1 && d.2) (c.2 && d.1) = true := by
  rcases c with ⟨a1, a2⟩; rcases d with ⟨b1, b2⟩
  revert hc hd h; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

/-- Two wires whose linear parts are distinct members of `{u1, u2, u1+u2}` multiply to the canonical
product `wireOf u1 * wireOf u2` plus a wire. -/
theorem rebase_wire (WA WB : Wire 9 j) (u1 u2 : Vec j) (hA : vec WA ∈ vtriple u1 u2)
    (hB : vec WB ∈ vtriple u1 u2) (hne : vec WA ≠ vec WB) :
    ∃ δ : Wire 9 j, ∀ x g, (WA.eval x g && WB.eval x g) =
      xor ((wireOf u1).eval x g && (wireOf u2).eval x g) (δ.eval x g) := by
  generalize hca : coef u1 u2 (vec WA) = ca
  generalize hcb : coef u1 u2 (vec WB) = cb
  have hdet := det_of_distinct ca cb (hca ▸ coef_nz _ _ _) (hcb ▸ coef_nz _ _ _)
    (hca ▸ hcb ▸ coef_ne u1 u2 _ _ hA hB hne)
  have eA : vec WA = comb ca u1 u2 := by rw [← hca, comb_coef u1 u2 _ hA]
  have eB : vec WB = comb cb u1 u2 := by rw [← hcb, comb_coef u1 u2 _ hB]
  let ka := WA.raw.const
  let kb := WB.raw.const
  let μ : Bool × Bool := (xor (xor (ca.1 && cb.1) (kb && ca.1)) (ka && cb.1),
                          xor (xor (ca.2 && cb.2) (kb && ca.2)) (ka && cb.2))
  let δv := comb μ u1 u2
  refine ⟨⟨⟨δv.1, ka && kb⟩, δv.2⟩, fun x g => ?_⟩
  have h1 : (wireOf u1).eval x g = veval u1 x g := by rw [eval_veval]; simp [wireOf, vec]
  have h2 : (wireOf u2).eval x g = veval u2 x g := by rw [eval_veval]; simp [wireOf, vec]
  have hd : (⟨⟨δv.1, ka && kb⟩, δv.2⟩ : Wire 9 j).eval x g = xor (veval δv x g) (ka && kb) := by
    rw [eval_veval]; rfl
  rw [eval_veval WA, eval_veval WB, eA, eB, h1, h2, hd, veval_comb, veval_comb, veval_comb]
  exact rebase_bool _ _ _ _ _ _ _ _ hdet

end Det3Seven
