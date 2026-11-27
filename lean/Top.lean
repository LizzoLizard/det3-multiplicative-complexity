import Wires
import VerifySound

/-!
# `MC(det3) ≥ 7`, conditional on the certificate

`det3_needs_seven`: if `certOK B S = true`, every XOR-AND circuit computing the 3×3 determinant over
GF(2) has at least 7 AND gates. The proof is kernel-checked; the only computation it relies on is the
Boolean `certOK B S`, which is evaluated outside the kernel (natively), and independently by the C search.

Outline of a 6-gate circuit `C` for `det`:
1. gate 0 is a genuine product (else 5 gates would do, contradicting `determinant_requires_six`);
2. a symmetry of `det` moves gate 0 onto a representative `R1 * R2` up to an affine term `β`;
3. on each of the six pieces of `R1 * R2`, gate 0 is affine, leaving a 5-gate circuit for a restriction
   of `det` (`level1_circuit`); the facts in `B` force gate 1's wire vectors into `G1`;
4. gate 1 is rebased to a canonical product `U1 * U2` plus a wire `δ`; on the 36 pieces of gate 1 the
   remaining 4 gates force gate 2's wire vectors (moved by the linear map `Tv`) into `G2`, which has no line.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

/-! ## Small facts -/

theorem nondeg_iff (a b : W n) :
    nondeg a b = true ↔ isZero n a = false ∧ isZero n b = false ∧ isZero n (add n a b) = false := by
  unfold nondeg
  cases isZero n a <;> cases isZero n b <;> cases isZero n (add n a b) <;> simp

theorem isZero_zero (n : Nat) : isZero n (zero n) = true := (isZero_iff n _).mpr rfl

theorem add_left_eq_self' (x y : W n) (h : add n x y = x) : y = zero n := by
  have := congrArg (add n x) h
  rw [← add_assoc', add_self, add_zero_left] at this; exact this

theorem add_cancel_mid (x y a : W n) : add n (add n x a) (add n y a) = add n x y := by
  calc add n (add n x a) (add n y a) = add n (add n x y) (add n a a) := by ac_rfl
    _ = add n x y := by rw [add_self, add_zero_right']

theorem all_pairs {α : Type} (L : List α) (f : α → α → Bool)
    (h : (L.all fun u => L.all fun u' => f u u') = true) (u u' : α) (hu : u ∈ L) (hu' : u' ∈ L) :
    f u u' = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h u hu) u' hu'

theorem mem_allVecs (u : Vec j) : u ∈ allVecs j := by
  simp only [allVecs, List.mem_flatMap, List.mem_map]
  exact ⟨u.1, all_worlds 9 u.1, u.2, all_worlds j u.2, rfl⟩

/-! ## Circuits on cells -/

theorem first_pullC (C : Circuit n (k+1)) (φ : Aff m n) (y : W m) :
    first (C.pullC φ) y = first C (φ.app y) := by
  rw [first_eq, first_eq, firstWires_pullC, pullW_eval, pullW_eval]

theorem first_elim (C : Circuit n (k+2)) (α : Form n) (x : W n) :
    first (elim C α) x =
      ((secondWires C).1.eval x (val α x, ()) && (secondWires C).2.eval x (val α x, ())) := by
  have e1 := subst_eval (secondWires C).1 α x (val α x, ()) rfl
  have e2 := subst_eval (secondWires C).2 α x (val α x, ()) rfl
  rw [first_eq, firstWires_elim]
  show (((secondWires C).1.subst α).eval x (wInit 0 (val α x, ())) &&
    ((secondWires C).2.subst α).eval x (wInit 0 (val α x, ()))) = _
  rw [e1, e2]

/-- Eliminating the first gate, which equals `α` on the image of `φ`, and pulling back along `φ`. -/
theorem cell_circuit {f : W n → Bool} (C : Circuit n (k+1)) (p : Wire n (k+1))
    (hc : ∀ x, p.eval x (C.run x) = f x) (α : Form n) (φ : Aff m n)
    (hα : ∀ y, first C (φ.app y) = val α (φ.app y)) :
    ∀ y, ((p.subst α).pullW φ).eval y (((elim C α).pullC φ).run y) = f (φ.app y) :=
  elim_pull_run C p hc α (fun x => first C x = val α x) (fun _ hx => hx) φ hα

theorem piece_on (A B : Form (m+1)) (hnd : nondeg A.bits B.bits = true)
    (q : Form (m+1) × Bool × Form (m+1)) (hq : q ∈ pieces A B) (y : W m) :
    (val A ((hyp m q.1.bits (xor q.2.1 q.1.const)).app y) &&
      val B ((hyp m q.1.bits (xor q.2.1 q.1.const)).app y)) =
      val q.2.2 ((hyp m q.1.bits (xor q.2.1 q.1.const)).app y) := by
  apply pieces_value A B _ q hq
  have hz : isZero (m+1) q.1.bits = false := by
    rw [nondeg_iff] at hnd
    simp only [pieces, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hnd.1 | exact hnd.2.1 | exact hnd.2.2
  simp only [val]; rw [hyp_on m q.1.bits _ hz y]; cases q.2.1 <;> cases q.1.const <;> rfl

theorem cell_mem {P Q : Form (n+1)} {t : Nat} {c : Cell n} (hc : c ∈ piecesCells n t P Q) :
    ∃ q ∈ pieces P Q,
      c = ⟨q.1.bits, xor q.2.1 q.1.const, restrict n t q.1.bits (xor q.2.1 q.1.const), q.2.2⟩ := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc; exact ⟨q, hq, rfl⟩

theorem cell_val {P Q : Form (n+1)} (hnd : nondeg P.bits Q.bits = true) (t : Nat) (c : Cell n)
    (hc : c ∈ piecesCells n t P Q) (y : W n) :
    (val P (c.φ.app y) && val Q (c.φ.app y)) = val c.G (c.φ.app y) := by
  obtain ⟨q, hq, rfl⟩ := cell_mem hc
  exact piece_on P Q hnd q hq y

theorem cell_table {P Q : Form (n+1)} (t : Nat) (c : Cell n) (hc : c ∈ piecesCells n t P Q) :
    c.t = restrict n t c.ℓ c.v := by
  obtain ⟨q, _, rfl⟩ := cell_mem hc; rfl

theorem cell_decode (c : Cell n) (t : Nat) (ht : c.t = restrict n t c.ℓ c.v) (y : W n) :
    decode n c.t y = decode (n+1) t (c.φ.app y) := by
  rw [ht, decode_restrict]; rfl

/-- A refuted restriction along `ℓ` makes `ℓ` bad: contrapositive form used at both levels. -/
theorem good_of_comp {B : Std.HashSet Key} (hv : ∀ k m t, memB B m k t = true → Refuted m k t)
    (n k t : Nat) (ℓ : W (n+1))
    (h : ∀ cc, Comp n k (fun y => decode (n+1) t ((hyp n ℓ cc).app y)) (fun _ => True)) :
    goodF B n k t ℓ = true := by
  unfold goodF
  cases h0 : memB B n k (restrict n t ℓ false) with
  | true => exact (hv _ _ _ h0 (by rw [← restrict_fun]; exact h false)).elim
  | false =>
    cases h1 : memB B n k (restrict n t ℓ true) with
    | true => exact (hv _ _ _ h1 (by rw [← restrict_fun]; exact h true)).elim
    | false => rfl

/-! ## Symmetry -/

def CompF (a b : W 9) : Prop :=
  ∃ (C : Circuit 9 6) (p : Wire 9 6), (∀ x, p.eval x (C.run x) = det x) ∧
    (firstWires C).1.raw.bits = a ∧ (firstWires C).2.raw.bits = b

theorem gen_det (h : gensOK = true) (g : Nat → Nat) (hg : g ∈ gens) (x : W 9) :
    det ((genAff g).app x) = det x := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h g hg) x (all_worlds 9 x)
  simpa using this

theorem sym_step (h : gensOK = true) (g : Nat → Nat) (hg : g ∈ gens) (a b : W 9) (hab : CompF a b) :
    CompF ((genAff g).2.pull a) ((genAff g).2.pull b) := by
  obtain ⟨C, p, hc, ha, hb⟩ := hab
  refine ⟨C.pullC (genAff g), p.pullW (genAff g), fun y => ?_, ?_, ?_⟩
  · rw [pullW_eval, pullC_run, hc, gen_det h g hg]
  · rw [firstWires_pullC, ← ha]; rfl
  · rw [firstWires_pullC, ← hb]; rfl

def genStep (a : W 9) (i : Nat) : W 9 :=
  match gens[i]? with | some g => (genAff g).2.pull a | none => a

theorem pullWord_eq (ws : List Nat) (a : W 9) : pullWord ws a = ws.foldl genStep a := rfl

theorem sym_word (h : gensOK = true) (ws : List Nat) :
    ∀ a b, CompF a b → CompF (pullWord ws a) (pullWord ws b) := by
  induction ws with
  | nil => intro a b hab; exact hab
  | cons i ws ih =>
    intro a b hab
    rw [pullWord_eq, pullWord_eq, List.foldl_cons, List.foldl_cons, ← pullWord_eq, ← pullWord_eq]
    apply ih
    unfold genStep
    rcases hgi : gens[i]? with _ | g
    · exact hab
    · exact sym_step h g (List.mem_of_getElem? hgi) a b hab

theorem symFits_spec {S : Std.HashMap Nat (Nat × List Nat)} {key : Nat} {a b : W 9}
    (h : symFits S key a b = true) :
    ∃ ws, ∃ r ∈ REPS, (tripleOf (word 9 r.1) (word 9 r.2)).contains (pullWord ws a) = true ∧
      (tripleOf (word 9 r.1) (word 9 r.2)).contains (pullWord ws b) = true ∧
      (pullWord ws a != pullWord ws b) = true := by
  unfold symFits at h
  revert h
  rcases S[key]? with _ | ⟨o, ws⟩
  · simp
  · dsimp only
    rcases hr : REPS[o]? with _ | r
    · simp
    · dsimp only
      intro h
      simp only [Bool.and_eq_true] at h
      exact ⟨ws, r, List.mem_of_getElem? hr, h.1.1, h.1.2, h.2⟩

theorem gate0_nondeg (C : Circuit 9 6) (p : Wire 9 6) (hc : ∀ x, p.eval x (C.run x) = det x) :
    nondeg (firstWires C).1.raw.bits (firstWires C).2.raw.bits = true := by
  cases h : nondeg (firstWires C).1.raw.bits (firstWires C).2.raw.bits
  · obtain ⟨D, q, hq⟩ := (first_gate C p hc).1 h
    have := determinant_requires_six D q (fun x => hq x trivial)
    omega
  · rfl

theorem sym_reduce (S : Std.HashMap Nat (Nat × List Nat)) (hS : symOK S = true)
    (C : Circuit 9 6) (p : Wire 9 6) (hc : ∀ x, p.eval x (C.run x) = det x) :
    ∃ o ∈ REPS, ∃ (C' : Circuit 9 6) (p' : Wire 9 6), (∀ x, p'.eval x (C'.run x) = det x) ∧
      (firstWires C').1.raw.bits ∈ tripleOf (word 9 o.1) (word 9 o.2) ∧
      (firstWires C').2.raw.bits ∈ tripleOf (word 9 o.1) (word 9 o.2) ∧
      (firstWires C').1.raw.bits ≠ (firstWires C').2.raw.bits := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨hg, hall⟩ := hS
  have hfit := hall _ (all_worlds 9 (firstWires C).1.raw.bits) _ (all_worlds 9 (firstWires C).2.raw.bits)
  rw [gate0_nondeg C p hc] at hfit
  obtain ⟨ws, r, hr, h1, h2, h3⟩ := symFits_spec (by simpa using hfit)
  obtain ⟨C', p', hc', e1, e2⟩ := sym_word hg ws _ _ ⟨C, p, hc, rfl, rfl⟩
  refine ⟨r, hr, C', p', hc', ?_, ?_, ?_⟩
  · rw [e1]; exact List.contains_iff_mem.mp h1
  · rw [e2]; exact List.contains_iff_mem.mp h2
  · rw [e1, e2]; exact bne_iff_ne.mp h3

/-! ## Wire vectors on cells -/

theorem lin1_bits (W1 : Wire 9 1) (β : Form 9) (c : Cell 8) :
    ((W1.subst (plus c.G β)).pullW c.φ).raw.bits = lin1 c (adjV β.bits (vec W1)) := by
  show (vec ((W1.subst (plus c.G β)).pullW c.φ)).1 = _
  rw [vec_pullW, vec_subst, vS_plus, lin1_eq]

theorem D1_bits (C : Circuit 9 6) (β : Form 9) (c : Cell 8) :
    (firstWires ((elim C (plus c.G β)).pullC c.φ)).1.raw.bits =
      lin1 c (adjV β.bits (vec (secondWires C).1)) ∧
    (firstWires ((elim C (plus c.G β)).pullC c.φ)).2.raw.bits =
      lin1 c (adjV β.bits (vec (secondWires C).2)) := by
  rw [firstWires_pullC, firstWires_elim]
  exact ⟨lin1_bits _ _ _, lin1_bits _ _ _⟩

/-- Gate 1 seen on gate-0 cell `c`: wire `u` as a form on the cell. -/
def pp (u : Vec 1) (c : Cell 8) : Form 8 := (((wireOf u).subst c.G).pullW c.φ).raw
/-- The rebasing wire `δ` as a form on cell `c`. -/
def dl (δ : Wire 9 1) (c : Cell 8) : Form 8 := ((δ.subst c.G).pullW c.φ).raw

/-- Fold a gate-1 tap into the gate-1 rebasing wire `d`. -/
def adj1 (d : W 9 × W 1) (v : W 9 × W 2) : W 9 × W 2 :=
  if v.2.1 then (add 9 v.1 d.1, (v.2.1, add 1 v.2.2 d.2)) else v

/-- The (cell-independent) linear change of gate-2 wire vectors caused by both rebasings. -/
def Tv (δ : Wire 9 1) (β : Form 9) (w : Vec 2) : Vec 2 := adj1 (vec δ) (adjV β.bits w)

theorem add1_fst (x y : W 1) : (add 1 x y).1 = xor x.1 y.1 := rfl

theorem adj1_comm (a : W 9) (φ : Aff 8 9) (d : W 9 × W 1) (v : W 9 × W 2) :
    adjV (vP φ (vS a d)).1 (vP φ (vS a v)) = vP φ (vS a (adj1 d v)) := by
  obtain ⟨r, t1, t0, u⟩ := v
  obtain ⟨e, s0, u'⟩ := d
  cases t1 <;> cases t0 <;> cases s0 <;>
    simp only [adjV, vP, vS, adj1, wLast, wInit, add1_fst, pull_add, if_true, if_false,
      Bool.false_eq_true, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, add_cancel_mid,
      Prod.mk.injEq, and_true, true_and]
  all_goals first | rfl | ac_rfl

theorem lin2_bits (W2 : Wire 9 2) (β : Form 9) (δ : Wire 9 1) (c : Cell 8) (d : Cell 7) :
    ((((W2.subst (plus c.G β)).pullW c.φ).subst (plus d.G (dl δ c))).pullW d.φ).raw.bits =
      lin2 c d (Tv δ β (vec W2)) := by
  show (vec ((((W2.subst (plus c.G β)).pullW c.φ).subst (plus d.G (dl δ c))).pullW d.φ)).1 = _
  have e : (dl δ c).bits = (vP c.φ (vS c.G.bits (vec δ))).1 := by
    show (vec ((δ.subst c.G).pullW c.φ)).1 = _
    rw [vec_pullW, vec_subst]
  rw [vec_pullW, vec_subst, vec_pullW, vec_subst, vS_plus, vS_plus, lin2_eq, Tv, e, adj1_comm]

theorem D2_bits (C : Circuit 9 6) (β : Form 9) (δ : Wire 9 1) (c : Cell 8) (d : Cell 7) :
    (firstWires ((elim ((elim C (plus c.G β)).pullC c.φ) (plus d.G (dl δ c))).pullC d.φ)).1.raw.bits =
      lin2 c d (Tv δ β (vec (thirdWires C).1)) ∧
    (firstWires ((elim ((elim C (plus c.G β)).pullC c.φ) (plus d.G (dl δ c))).pullC d.φ)).2.raw.bits =
      lin2 c d (Tv δ β (vec (thirdWires C).2)) := by
  rw [firstWires_pullC, firstWires_elim, secondWires_pullC, secondWires_elim]
  exact ⟨lin2_bits _ _ _ _ _, lin2_bits _ _ _ _ _⟩

/-! ## Level 1: the six gate-0 cells -/

theorem level1_circuit (C : Circuit 9 6) (p : Wire 9 6) (hc : ∀ x, p.eval x (C.run x) = det x)
    (P Q β : Form 9) (h0 : ∀ x, first C x = xor (val P x && val Q x) (val β x))
    (hnd : nondeg P.bits Q.bits = true) (c : Cell 8) (hcm : c ∈ piecesCells 8 detT P Q) (y : W 8) :
    ((p.subst (plus c.G β)).pullW c.φ).eval y (((elim C (plus c.G β)).pullC c.φ).run y) =
      decode 8 c.t y := by
  rw [cell_circuit C p hc (plus c.G β) c.φ (fun z => by rw [h0, cell_val hnd detT c hcm z, val_plus]) y,
    cell_decode c detT (cell_table detT c hcm), detT, decode_tabulate]

/-- Gate 1 on a gate-0 cell, after rebasing it to `wireOf u * wireOf u' + δ`. -/
theorem level1_first (C : Circuit 9 6) (β : Form 9) (u u' : Vec 1) (δ : Wire 9 1)
    (hδ : ∀ x g, ((adjW β (secondWires C).1).eval x g && (adjW β (secondWires C).2).eval x g) =
      xor ((wireOf u).eval x g && (wireOf u').eval x g) (δ.eval x g)) (c : Cell 8) (y : W 8) :
    first ((elim C (plus c.G β)).pullC c.φ) y = xor (val (pp u c) y && val (pp u' c) y) (val (dl δ c) y) := by
  rw [first_pullC, first_elim, val_plus, eval_adj1, eval_adj1, hδ]
  simp only [pp, dl, pipe1_val]

def strict1 (B : Std.HashSet Key) (o : Nat × Nat) : List (Cell 8) :=
  (cells0 o).filter fun c => memB B 8 4 c.t

def G1s (B : Std.HashSet Key) (o : Nat × Nat) : List (Vec 1) :=
  (allVecs 1).filter fun u => (strict1 B o).all fun c =>
    let a := lin1 c u
    !isZero 8 a && goodF B 7 4 c.t a

theorem orbitOK_eq (B : Std.HashSet Key) (o : Nat × Nat) : orbitOK B o =
    (nondeg (repForms o).1.bits (repForms o).2.bits &&
      ((cells0 o).any (fun c => memB B 8 5 c.t) ||
       (!(strict1 B o).isEmpty && (G1s B o).all fun u => (G1s B o).all fun u' =>
         !(vord u < vord u' && vord u' < vord (vadd u u') && (G1s B o).contains (vadd u u')) ||
           level2 B (cells0 o) u u'))) := rfl

def sub2 (cs : List (Cell 8)) (u1 u2 : Vec 1) : List (Cell 8 × Cell 7) := cs.flatMap fun c =>
  if nondeg (pp u1 c).bits (pp u2 c).bits then (piecesCells 7 c.t (pp u1 c) (pp u2 c)).map (c, ·) else []

def strict2 (B : Std.HashSet Key) (cs : List (Cell 8)) (u1 u2 : Vec 1) : List (Cell 8 × Cell 7) :=
  (sub2 cs u1 u2).filter fun cd => memB B 7 3 cd.2.t

def G2s (B : Std.HashSet Key) (cs : List (Cell 8)) (u1 u2 : Vec 1) : List (Vec 2) :=
  (allVecs 2).filter fun w => (strict2 B cs u1 u2).all fun cd =>
    let a := lin2 cd.1 cd.2 w
    !isZero 7 a && goodF B 6 3 cd.2.t a

theorem level2_eq (B : Std.HashSet Key) (cs : List (Cell 8)) (u1 u2 : Vec 1) : level2 B cs u1 u2 =
    (G2s B cs u1 u2).all fun w => (G2s B cs u1 u2).all fun w' => !(G2s B cs u1 u2).contains (vadd w w') :=
  rfl

theorem mem_sub2 {cs : List (Cell 8)} {u1 u2 : Vec 1} {cd : Cell 8 × Cell 7} (h : cd ∈ sub2 cs u1 u2) :
    cd.1 ∈ cs ∧ nondeg (pp u1 cd.1).bits (pp u2 cd.1).bits = true ∧
      cd.2 ∈ piecesCells 7 cd.1.t (pp u1 cd.1) (pp u2 cd.1) := by
  simp only [sub2, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  split at h
  · rename_i hn
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact ⟨hc, hn, hd⟩
  · simp at h

/-- On a strict gate-0 cell, gate 1's forms are a line of good forms. -/
theorem level1_strict {B : Std.HashSet Key} (hv : ∀ k m t, memB B m k t = true → Refuted m k t)
    (C : Circuit 9 6) (p : Wire 9 6) (hc : ∀ x, p.eval x (C.run x) = det x) (o : Nat × Nat) (β : Form 9)
    (h0 : ∀ x, first C x = xor (val (repForms o).1 x && val (repForms o).2 x) (val β x))
    (hnd : nondeg (repForms o).1.bits (repForms o).2.bits = true) (c : Cell 8) (hcs : c ∈ strict1 B o) :
    nondeg (lin1 c (adjV β.bits (vec (secondWires C).1))) (lin1 c (adjV β.bits (vec (secondWires C).2))) = true ∧
    goodF B 7 4 c.t (lin1 c (adjV β.bits (vec (secondWires C).1))) = true ∧
    goodF B 7 4 c.t (lin1 c (adjV β.bits (vec (secondWires C).2))) = true ∧
    goodF B 7 4 c.t (add 8 (lin1 c (adjV β.bits (vec (secondWires C).1)))
      (lin1 c (adjV β.bits (vec (secondWires C).2)))) = true := by
  obtain ⟨hcm, hm4⟩ := List.mem_filter.mp hcs
  have hD := level1_circuit C p hc _ _ β h0 hnd c hcm
  have hg := first_gate (f := decode 8 c.t) _ _ hD
  obtain ⟨eA, eB⟩ := D1_bits C β c
  rw [eA, eB] at hg
  cases hn : nondeg (lin1 c (adjV β.bits (vec (secondWires C).1))) (lin1 c (adjV β.bits (vec (secondWires C).2)))
  · exact (hv 4 8 c.t hm4 (hg.1 hn)).elim
  · refine ⟨rfl, ?_, ?_, ?_⟩ <;> apply good_of_comp hv <;> intro cc <;> exact hg.2 hn _ (by simp) cc

/-- On a strict gate-1 cell, gate 2's (transformed) forms are a line of good forms. -/
theorem level2_strict {B : Std.HashSet Key} (hv : ∀ k m t, memB B m k t = true → Refuted m k t)
    (C : Circuit 9 6) (p : Wire 9 6) (hc : ∀ x, p.eval x (C.run x) = det x) (o : Nat × Nat) (β : Form 9)
    (h0 : ∀ x, first C x = xor (val (repForms o).1 x && val (repForms o).2 x) (val β x))
    (hnd : nondeg (repForms o).1.bits (repForms o).2.bits = true) (u u' : Vec 1) (δ : Wire 9 1)
    (hδ : ∀ x g, ((adjW β (secondWires C).1).eval x g && (adjW β (secondWires C).2).eval x g) =
      xor ((wireOf u).eval x g && (wireOf u').eval x g) (δ.eval x g))
    (cd : Cell 8 × Cell 7) (hcd : cd ∈ strict2 B (cells0 o) u u') :
    nondeg (lin2 cd.1 cd.2 (Tv δ β (vec (thirdWires C).1))) (lin2 cd.1 cd.2 (Tv δ β (vec (thirdWires C).2))) = true ∧
    goodF B 6 3 cd.2.t (lin2 cd.1 cd.2 (Tv δ β (vec (thirdWires C).1))) = true ∧
    goodF B 6 3 cd.2.t (lin2 cd.1 cd.2 (Tv δ β (vec (thirdWires C).2))) = true ∧
    goodF B 6 3 cd.2.t (add 7 (lin2 cd.1 cd.2 (Tv δ β (vec (thirdWires C).1)))
      (lin2 cd.1 cd.2 (Tv δ β (vec (thirdWires C).2)))) = true := by
  obtain ⟨hsub, hm3⟩ := List.mem_filter.mp hcd
  obtain ⟨hcm, hnd2, hdm⟩ := mem_sub2 hsub
  have hD1 := level1_circuit C p hc _ _ β h0 hnd cd.1 hcm
  have hα2 : ∀ z, first ((elim C (plus cd.1.G β)).pullC cd.1.φ) (cd.2.φ.app z) =
      val (plus cd.2.G (dl δ cd.1)) (cd.2.φ.app z) := by
    intro z
    rw [level1_first C β u u' δ hδ cd.1, cell_val hnd2 cd.1.t cd.2 hdm z, val_plus]
  have hD2 := fun z => (cell_circuit _ _ hD1 _ _ hα2 z).trans
    (cell_decode cd.2 cd.1.t (cell_table cd.1.t cd.2 hdm) z).symm
  have hg := first_gate (f := decode 7 cd.2.t) _ _ hD2
  obtain ⟨eA, eB⟩ := D2_bits C β δ cd.1 cd.2
  rw [eA, eB] at hg
  cases hn : nondeg (lin2 cd.1 cd.2 (Tv δ β (vec (thirdWires C).1))) (lin2 cd.1 cd.2 (Tv δ β (vec (thirdWires C).2)))
  · exact (hv 3 7 cd.2.t hm3 (hg.1 hn)).elim
  · refine ⟨rfl, ?_, ?_, ?_⟩ <;> apply good_of_comp hv <;> intro cc <;> exact hg.2 hn _ (by simp) cc

/-! ## Sorting a line by `vord` -/

theorem vord_inj (u v : Vec j) (h : vord u = vord v) : u = v := by
  have h1 := idx_lt 9 u.1
  have h2 := idx_lt 9 v.1
  unfold vord at h
  rw [show (2:Nat)^9 = 512 from rfl] at h1 h2 h
  have e1 : idx 9 u.1 = idx 9 v.1 := by omega
  have e2 : idx j u.2 = idx j v.2 := by omega
  exact Prod.ext (idx_inj 9 _ _ e1) (idx_inj j _ _ e2)

theorem vadd_comm (u v : Vec j) : vadd u v = vadd v u := by
  simp only [vadd, add_comm' 9 u.1, add_comm' j u.2]

theorem vadd_cancel_left (u v : Vec j) : vadd u (vadd u v) = v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  simp only [vadd, ← add_assoc', add_self, add_zero_left]

theorem vadd_cancel_right (u v : Vec j) : vadd (vadd u v) v = u := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  simp only [vadd, add_assoc', add_self, add_zero_right']

theorem sort3 (X Y : Vec 1) (h1 : X ≠ Y) (h2 : X ≠ vadd X Y) (h3 : Y ≠ vadd X Y) :
    ∃ u u', u ∈ [X, Y, vadd X Y] ∧ u' ∈ [X, Y, vadd X Y] ∧ vadd u u' ∈ [X, Y, vadd X Y] ∧
      vord u < vord u' ∧ vord u' < vord (vadd u u') ∧ X ∈ vtriple u u' ∧ Y ∈ vtriple u u' := by
  have n1 : vord X ≠ vord Y := fun h => h1 (vord_inj _ _ h)
  have n2 : vord X ≠ vord (vadd X Y) := fun h => h2 (vord_inj _ _ h)
  have n3 : vord Y ≠ vord (vadd X Y) := fun h => h3 (vord_inj _ _ h)
  have eYX : vadd Y X = vadd X Y := vadd_comm _ _
  have eXZ : vadd X (vadd X Y) = Y := vadd_cancel_left _ _
  have eZX : vadd (vadd X Y) X = Y := by rw [vadd_comm, eXZ]
  have eYZ : vadd Y (vadd X Y) = X := by rw [vadd_comm X Y, vadd_cancel_left]
  have eZY : vadd (vadd X Y) Y = X := vadd_cancel_right _ _
  rcases Nat.lt_or_gt_of_ne n1 with a | a <;> rcases Nat.lt_or_gt_of_ne n2 with b | b <;>
    rcases Nat.lt_or_gt_of_ne n3 with c | c
  · exact ⟨X, Y, by simp, by simp, by simp, a, c, by simp [vtriple], by simp [vtriple]⟩
  · exact ⟨X, vadd X Y, by simp, by simp, by simp [eXZ], b, by rw [eXZ]; exact c,
      by simp [vtriple], by simp [vtriple, ← vadd_eq, eXZ]⟩
  · omega
  · exact ⟨vadd X Y, X, by simp, by simp, by simp [eZX], b, by rw [eZX]; exact a,
      by simp [vtriple], by simp [vtriple, ← vadd_eq, eZX]⟩
  · exact ⟨Y, X, by simp, by simp, by simp [eYX], a, by rw [eYX]; exact b,
      by simp [vtriple], by simp [vtriple]⟩
  · omega
  · exact ⟨Y, vadd X Y, by simp, by simp, by simp [eYZ], c, by rw [eYZ]; exact b,
      by simp [vtriple, ← vadd_eq, eYZ], by simp [vtriple]⟩
  · exact ⟨vadd X Y, Y, by simp, by simp, by simp [eZY], c, by rw [eZY]; exact a,
      by simp [vtriple, ← vadd_eq, eZY], by simp [vtriple]⟩

/-! ## One orbit -/

theorem tri_vtriple {a r1 r2 : W 9} (h : a ∈ tripleOf r1 r2) (t : W 0) :
    (a, t) ∈ vtriple ((r1, ()) : W 9 × W 0) (r2, ()) := by
  simp only [tripleOf, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact List.mem_cons_self _ _
  · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))

theorem orbit_sound (B : Std.HashSet Key) (hv : ∀ k m t, memB B m k t = true → Refuted m k t)
    (o : Nat × Nat) (ho : orbitOK B o = true) (C : Circuit 9 6) (p : Wire 9 6)
    (hc : ∀ x, p.eval x (C.run x) = det x)
    (hA : (firstWires C).1.raw.bits ∈ tripleOf (word 9 o.1) (word 9 o.2))
    (hB : (firstWires C).2.raw.bits ∈ tripleOf (word 9 o.1) (word 9 o.2))
    (hne : (firstWires C).1.raw.bits ≠ (firstWires C).2.raw.bits) : False := by
  rw [orbitOK_eq] at ho
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at ho
  -- gate 0 is `R1 * R2 + β`
  obtain ⟨δ0, hδ0⟩ := rebase_wire (firstWires C).1 (firstWires C).2
    ((word 9 o.1, ()) : W 9 × W 0) (word 9 o.2, ()) (tri_vtriple hA _) (tri_vtriple hB _)
    (fun h => hne (congrArg Prod.fst h))
  have h0 : ∀ x, first C x = xor (val (repForms o).1 x && val (repForms o).2 x) (val δ0.raw x) := by
    intro x
    have := hδ0 x ()
    rw [first_eq]; simp only [wire0_eval] at this ⊢; exact this
  obtain ⟨hnd, hdead | ⟨hne1, hG1⟩⟩ := ho
  -- an orbit whose cells already need 6 gates
  · obtain ⟨c, hcm, h5⟩ := hdead
    exact hv 5 8 c.t h5 ⟨_, _, fun y _ => level1_circuit C p hc _ _ δ0.raw h0 hnd c hcm y⟩
  -- gate 1 lies on a line of `G1`
  have S1 := level1_strict hv C p hc o δ0.raw h0 hnd
  generalize hUA : adjV δ0.raw.bits (vec (secondWires C).1) = UA at S1
  generalize hUB : adjV δ0.raw.bits (vec (secondWires C).2) = UB at S1
  have memG1 : ∀ U, (∀ c ∈ strict1 B o, isZero 8 (lin1 c U) = false ∧ goodF B 7 4 c.t (lin1 c U) = true) →
      U ∈ G1s B o := by
    intro U hU
    simp only [G1s, List.mem_filter, List.all_eq_true]
    exact ⟨mem_allVecs U, fun c hc => by simp [hU c hc]⟩
  have inA : UA ∈ G1s B o := memG1 _ fun c h => ⟨((nondeg_iff _ _).mp (S1 c h).1).1, (S1 c h).2.1⟩
  have inB : UB ∈ G1s B o := memG1 _ fun c h => ⟨((nondeg_iff _ _).mp (S1 c h).1).2.1, (S1 c h).2.2.1⟩
  have inAB : vadd UA UB ∈ G1s B o := memG1 _ fun c h => by
    rw [lin1_add]; exact ⟨((nondeg_iff _ _).mp (S1 c h).1).2.2, (S1 c h).2.2.2⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 ∈ strict1 B o := by
    cases hs : strict1 B o with
    | nil => simp [hs] at hne1
    | cons c l => exact ⟨c, List.mem_cons_self _ _⟩
  obtain ⟨z1, z2, z3⟩ := (nondeg_iff _ _).mp (S1 c0 hc0).1
  have d1 : UA ≠ UB := by
    intro h; rw [h, add_self, isZero_zero] at z3; exact absurd z3 (by decide)
  have d2 : UA ≠ vadd UA UB := by
    intro h
    have e := congrArg (lin1 c0) h.symm
    rw [lin1_add] at e
    rw [add_left_eq_self' _ _ e, isZero_zero] at z2; exact absurd z2 (by decide)
  have d3 : UB ≠ vadd UA UB := by
    intro h
    have e := congrArg (lin1 c0) h.symm
    rw [lin1_add, add_comm'] at e
    rw [add_left_eq_self' _ _ e, isZero_zero] at z1; exact absurd z1 (by decide)
  obtain ⟨u, u', hu, hu', huu, lt1, lt2, hXu, hYu⟩ := sort3 UA UB d1 d2 d3
  have inG : ∀ w ∈ [UA, UB, vadd UA UB], w ∈ G1s B o := by
    intro w hw; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hL2 := all_pairs _ _ hG1 u u' (inG u hu) (inG u' hu')
  have hcont : (G1s B o).contains (vadd u u') = true := List.contains_iff_mem.mpr (inG _ huu)
  simp only [lt1, lt2, hcont, decide_true, Bool.and_true, Bool.true_and, Bool.not_true,
    Bool.false_or] at hL2
  -- gate 1 is `U1 * U2 + δ1`
  obtain ⟨δ1, hδ1⟩ := rebase_wire (adjW δ0.raw (secondWires C).1) (adjW δ0.raw (secondWires C).2) u u'
    (by rw [vec_adjW, hUA]; exact hXu) (by rw [vec_adjW, hUB]; exact hYu)
    (by rw [vec_adjW, vec_adjW, hUA, hUB]; exact d1)
  -- gate 2 lies on a line of `G2`, which has none
  have S2 := level2_strict hv C p hc o δ0.raw h0 hnd u u' δ1 hδ1
  have memG2 : ∀ w, (∀ cd ∈ strict2 B (cells0 o) u u',
      isZero 7 (lin2 cd.1 cd.2 w) = false ∧ goodF B 6 3 cd.2.t (lin2 cd.1 cd.2 w) = true) →
      w ∈ G2s B (cells0 o) u u' := by
    intro w hw
    simp only [G2s, List.mem_filter, List.all_eq_true]
    exact ⟨mem_allVecs w, fun cd h => by simp [hw cd h]⟩
  have tA := memG2 _ fun cd h => ⟨((nondeg_iff _ _).mp (S2 cd h).1).1, (S2 cd h).2.1⟩
  have tB := memG2 _ fun cd h => ⟨((nondeg_iff _ _).mp (S2 cd h).1).2.1, (S2 cd h).2.2.1⟩
  have tAB := memG2 (vadd (Tv δ1 δ0.raw (vec (thirdWires C).1)) (Tv δ1 δ0.raw (vec (thirdWires C).2)))
    fun cd h => by rw [lin2_add]; exact ⟨((nondeg_iff _ _).mp (S2 cd h).1).2.2, (S2 cd h).2.2.2⟩
  rw [level2_eq] at hL2
  have := all_pairs _ _ hL2 _ _ tA tB
  rw [List.contains_iff_mem.mpr tAB] at this
  exact absurd this (by decide)

/-! ## The theorem -/

theorem no_six (B : Std.HashSet Key) (S : Std.HashMap Nat (Nat × List Nat)) (h : certOK B S = true)
    (C : Circuit 9 6) (p : Wire 9 6) (hc : ∀ x, p.eval x (C.run x) = det x) : False := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hB, hS⟩, hR⟩ := h
  obtain ⟨o, ho, C', p', hc', hA, hB', hne⟩ := sym_reduce S hS C p hc
  exact orbit_sound B (verify_sound B hB) o (hR o ho) C' p' hc' hA hB' hne

/-- **Main theorem.** Conditional on the finite check `certOK B S = true`, the 3×3 determinant over
GF(2) has multiplicative complexity at least 7 (XOR-AND circuits with arbitrary affine inputs,
constants and fan-out). -/
theorem det3_needs_seven (B : Std.HashSet Key) (S : Std.HashMap Nat (Nat × List Nat))
    (h : certOK B S = true) (C : Circuit 9 k) (p : Wire 9 k) (hc : ∀ x, p.eval x (C.run x) = det x) :
    7 ≤ k := by
  by_cases hk : k ≤ 6
  · obtain ⟨D, q, hq⟩ := pad C p hk
    exact (no_six B S h D q (fun x => (hq x).trans (hc x))).elim
  · omega

end Det3Seven
