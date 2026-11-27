import WalshCheck

/-!
# Soundness of the fact verifier

`verify_sound`: if `verifyAll B = true`, every fact queried through `memB B` is true, i.e. the table
has no circuit with that many AND gates. The heart is `first_gate`: a circuit's first gate is either
affine (one gate fewer suffices) or its three linear forms `a, b, a+b` are nonzero and each hyperplane
restriction along them has a circuit with one gate fewer.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

def Refuted (m k t : Nat) : Prop := ¬ Comp m k (decode m t) (fun _ => True)

theorem isZero_iff (n : Nat) (x : W n) : isZero n x = true ↔ x = zero n := by
  induction n with
  | zero => simp [isZero]; rfl
  | succ n ih =>
    rcases x with ⟨b, x⟩
    simp only [isZero, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; injection h with h1 h2; exact ⟨h1, h2⟩

theorem add_self (n : Nat) (a : W n) : add n a a = zero n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add, zero, ih]

theorem add_eq_zero (n : Nat) (a b : W n) (h : add n a b = zero n) : a = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨x, a⟩; rcases b with ⟨y, b⟩
    injection h with h1 h2
    have := ih a b h2; subst this
    cases x <;> cases y <;> simp_all

theorem comp_addAff {f : W n → Bool} {T : W n → Prop} (α : Form n) :
    Comp n k f T → Comp n k (fun x => xor (f x) (val α x)) T := by
  rintro ⟨C, p, hc⟩
  refine ⟨C, ⟨plus p.raw α, p.taps⟩, fun x hx => ?_⟩
  have := hc x hx
  simp only [Wire.eval, val_plus] at this ⊢
  rw [← this]; cases val p.raw x <;> cases val α x <;> cases dot k p.taps (C.run x) <;> rfl

theorem comp_norm (m k t : Nat) :
    Comp m k (decode m t) (fun _ => True) → Comp m k (decode m (norm m t)) (fun _ => True) := by
  intro h
  have := comp_addAff (normForm m t) h
  have e : (fun x => decode m (norm m t) x) = (fun x => xor (decode m t x) (val (normForm m t) x)) := by
    funext x; rw [decode_norm]
  rw [show decode m (norm m t) = fun x => decode m (norm m t) x from rfl, e]; exact this

theorem comp0_affine {f : W n → Bool} (h : Comp n 0 f (fun _ => True)) : ∃ α : Form n, ∀ x, f x = val α x := by
  obtain ⟨C, p, hc⟩ := h
  refine ⟨p.raw, fun x => ?_⟩
  rw [← hc x trivial]; cases C; simp [Wire.eval, Circuit.run, dot]

theorem comp_pad {f : W n → Bool} {T : W n → Prop} (hjk : j ≤ k) : Comp n j f T → Comp n k f T := by
  rintro ⟨C, p, hc⟩
  obtain ⟨D, q, hq⟩ := pad C p hjk
  exact ⟨D, q, fun x hx => (hq x).trans (hc x hx)⟩

theorem val_zero_bits (A : Form n) (h : A.bits = zero n) (x : W n) : val A x = A.const := by
  simp [val, h, dot_zero]

/-- The first gate of a circuit: degenerate (then one gate fewer suffices), or a line of good forms. -/
theorem first_gate {f : W (m+1) → Bool} (D : Circuit (m+1) (k+1)) (p : Wire (m+1) (k+1))
    (hc : ∀ x, p.eval x (D.run x) = f x) :
    (nondeg (firstWires D).1.raw.bits (firstWires D).2.raw.bits = false → Comp (m+1) k f (fun _ => True)) ∧
    (nondeg (firstWires D).1.raw.bits (firstWires D).2.raw.bits = true →
      ∀ ℓ ∈ [(firstWires D).1.raw.bits, (firstWires D).2.raw.bits,
             add (m+1) (firstWires D).1.raw.bits (firstWires D).2.raw.bits],
      ∀ c, Comp m k (fun y => f ((hyp m ℓ c).app y)) (fun _ => True)) := by
  generalize hA : (firstWires D).1.raw = A
  generalize hB : (firstWires D).2.raw = B
  have hfirst : ∀ x, first D x = (val A x && val B x) := by
    intro x; rw [first_eq, wire0_eval, wire0_eval, hA, hB]
  have hc' : ∀ x, (fun _ => True) x → p.eval x (D.run x) = f x := fun x _ => hc x
  constructor
  · intro hnd
    simp only [nondeg, Bool.and_eq_false_iff, Bool.not_eq_false'] at hnd
    rcases hnd with (ha | hb) | hab
    · have ha := (isZero_iff _ _).mp ha
      refine comp_elim D p hc' (if A.const then B else nilForm (m+1)) (fun x _ => ?_)
      rw [hfirst, val_zero_bits A ha]; cases A.const <;> simp [val_nil]
    · have hb := (isZero_iff _ _).mp hb
      refine comp_elim D p hc' (if B.const then A else nilForm (m+1)) (fun x _ => ?_)
      rw [hfirst, val_zero_bits B hb]; cases B.const <;> simp [val_nil]
    · have hab := add_eq_zero _ _ _ ((isZero_iff _ _).mp hab)
      refine comp_elim D p hc' (if xor A.const B.const then nilForm (m+1) else A) (fun x _ => ?_)
      rw [hfirst]
      have : val B x = xor (val A x) (xor A.const B.const) := by
        simp only [val, hab]; cases dot (m+1) B.bits x <;> cases A.const <;> cases B.const <;> rfl
      rw [this]; cases A.const <;> cases B.const <;> simp [val_nil]
  · intro hnd
    simp only [nondeg, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    obtain ⟨⟨ha, hb⟩, hab⟩ := hnd
    have hp := six_pieces D p hc'
    rw [hA, hB] at hp
    -- restricting to a piece `val F x = v` along `hyp m F.bits (v ⊕ F.const)`
    have piece : ∀ (F G : Form (m+1)) (v : Bool), isZero (m+1) F.bits = false →
        (F, v, G) ∈ pieces A B → Comp m k (fun y => f ((hyp m F.bits (xor v F.const)).app y)) (fun _ => True) := by
      intro F G v hF hq
      apply comp_pull (hyp m F.bits (xor v F.const)) _ (hp _ hq)
      intro y; refine ⟨trivial, ?_⟩
      show val F _ = v
      simp only [val]; rw [hyp_on m F.bits _ hF y]; cases v <;> cases F.const <;> rfl
    intro ℓ hℓ c
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hℓ
    rcases hℓ with rfl | rfl | rfl
    · have := piece A (if xor c A.const then B else nilForm _) (xor c A.const) ha
        (by cases xor c A.const <;> simp [pieces])
      simpa [Bool.xor_assoc] using this
    · have := piece B (if xor c B.const then A else nilForm _) (xor c B.const) hb
        (by cases xor c B.const <;> simp [pieces])
      simpa [Bool.xor_assoc] using this
    · have := piece (plus A B) (if xor c (plus A B).const then nilForm _ else A) (xor c (plus A B).const) hab
        (by cases xor c (plus A B).const <;> simp [pieces])
      simpa [Bool.xor_assoc, plus] using this

/-- Minimal-gate argument: a non-affine function with a `k`-gate circuit has a line of forms whose
hyperplane restrictions all have `(k-1)`-gate circuits. -/
theorem line_exists {f : W (m+1) → Bool} (hna : ¬ Comp (m+1) 0 f (fun _ => True)) :
    ∀ k, Comp (m+1) (k+1) f (fun _ => True) →
      ∃ a b : W (m+1), nondeg a b = true ∧
        ∀ ℓ ∈ [a, b, add (m+1) a b], ∀ c, Comp m k (fun y => f ((hyp m ℓ c).app y)) (fun _ => True) := by
  intro k
  induction k with
  | zero =>
    rintro ⟨D, p, hc⟩
    have hg := first_gate D p (fun x => hc x trivial)
    cases hnd : nondeg (firstWires D).1.raw.bits (firstWires D).2.raw.bits
    · exact absurd (hg.1 hnd) hna
    · exact ⟨_, _, hnd, hg.2 hnd⟩
  | succ k ih =>
    rintro ⟨D, p, hc⟩
    have hg := first_gate D p (fun x => hc x trivial)
    cases hnd : nondeg (firstWires D).1.raw.bits (firstWires D).2.raw.bits
    · obtain ⟨a, b, h1, h2⟩ := ih (hg.1 hnd)
      exact ⟨a, b, h1, fun ℓ hℓ c => comp_pad (Nat.le_succ k) (h2 ℓ hℓ c)⟩
    · exact ⟨_, _, hnd, hg.2 hnd⟩

theorem restrict_fun (m t : Nat) (ℓ : W (m+1)) (c : Bool) :
    (fun y => decode (m+1) t ((hyp m ℓ c).app y)) = decode m (restrict m t ℓ c) := by
  funext y; rw [decode_restrict]

theorem lineFree_spec (gs : List (W n)) (h : lineFree gs = true) (a b : W n) (ha : a ∈ gs) (hb : b ∈ gs) :
    add n a b ∉ gs := by
  simp only [lineFree, List.all_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro hab
  have := h a ha b hb
  simp [hab] at this

theorem mem_of_memB (B : Std.HashSet Key) (m k t : Nat) (h : memB B m k t = true) :
    (m, k, norm m t) ∈ B.toList := by
  rw [Std.HashSet.mem_toList]; exact Std.HashSet.mem_iff_contains.mpr h

/-- Every claimed fact is true. -/
theorem verify_sound (B : Std.HashSet Key) (hB : verifyAll B = true) :
    ∀ k m t, memB B m k t = true → Refuted m k t := by
  have step : ∀ e ∈ B.toList, stepOK B e = true := by
    simpa [verifyAll, List.all_eq_true] using hB
  intro k
  induction k with
  | zero =>
    intro m t hm hcomp
    have hs := step _ (mem_of_memB B m 0 t hm)
    simp only [stepOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨α, hα⟩ := comp0_affine (comp_norm m 0 t hcomp)
    exact hs.1 (norm_affine m _ α hα)
  | succ k ih =>
    intro m t hm hcomp
    have hs := step _ (mem_of_memB B m (k+1) t hm)
    have hc0 := comp_norm m (k+1) t hcomp
    generalize ht0 : norm m t = t0 at hs hc0
    cases m with
    | zero => simp [stepOK] at hs
    | succ m =>
      simp only [stepOK, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true'] at hs
      obtain ⟨hne, hw | hl⟩ := hs
      · rw [walsh_sound (m+1) (k+1) _ (by omega) (comp_norm _ _ _ hc0)] at hw; exact absurd hw (by decide)
      · -- `norm t0` is not affine
        have hna : ¬ Comp (m+1) 0 (decode (m+1) (norm (m+1) t0)) (fun _ => True) := by
          intro h0
          obtain ⟨β, hβ⟩ := comp0_affine h0
          apply hne
          apply norm_affine (m+1) t0 (plus β (normForm (m+1) t0))
          intro x; have := hβ x; rw [decode_norm] at this
          rw [val_plus, ← this]; cases decode (m+1) t0 x <;> cases val (normForm (m+1) t0) x <;> rfl
        obtain ⟨a, b, hnd, hch⟩ := line_exists hna k (comp_norm _ _ _ hc0)
        have good : ∀ ℓ ∈ [a, b, add (m+1) a b], ℓ ∈ (worlds (m+1)).filter (fun ℓ => !isZero (m+1) ℓ &&
            !(memB B m k (restrict m (norm (m+1) t0) ℓ false) || memB B m k (restrict m (norm (m+1) t0) ℓ true))) := by
          intro ℓ hℓ
          have hz : isZero (m+1) ℓ = false := by
            simp only [nondeg, Bool.and_eq_true, Bool.not_eq_true'] at hnd
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hℓ
            rcases hℓ with rfl | rfl | rfl <;> simp [hnd]
          have hb : ∀ c, memB B m k (restrict m (norm (m+1) t0) ℓ c) = false := by
            intro c
            cases hmb : memB B m k (restrict m (norm (m+1) t0) ℓ c)
            · rfl
            · exact absurd (by rw [← restrict_fun]; exact hch ℓ hℓ c) (ih m _ hmb)
          simp [List.mem_filter, all_worlds, hz, hb]
        exact lineFree_spec _ hl a b (good a (by simp)) (good b (by simp)) (good _ (by simp))

end Det3Seven
