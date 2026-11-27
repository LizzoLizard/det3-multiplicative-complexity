import Det3Five

/-!
# Gate elimination on a set

`Comp n k f T`: some XOR-AND circuit with `k` AND gates agrees with `f` on the set `T`.
If the first (oldest) gate of a circuit agrees on `T` with an affine form `α`, substituting `α` for it
gives a circuit with one gate fewer that still agrees with `f` on `T` (`comp_elim`). A gate `A*B` is
affine on each of the six pieces `A=c`, `B=c`, `A+B=c` (`six_pieces`).
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

/-- Gate words are newest-first; `wLast` is the oldest coordinate, `wInit` the rest. -/
def wLast : (k : Nat) → W (k+1) → Bool
  | 0, w => w.1
  | k+1, w => wLast k w.2

def wInit : (k : Nat) → W (k+1) → W k
  | 0, _ => ()
  | k+1, w => (w.1, wInit k w.2)

theorem dot_split (k : Nat) (t g : W (k+1)) :
    dot (k+1) t g = xor (dot k (wInit k t) (wInit k g)) (wLast k t && wLast k g) := by
  induction k with
  | zero => simp [dot, wInit, wLast]
  | succ k ih =>
    show xor (t.1 && g.1) (dot (k+1) t.2 g.2) =
      xor (xor (t.1 && g.1) (dot k (wInit k t.2) (wInit k g.2))) (wLast k t.2 && wLast k g.2)
    rw [ih, Bool.xor_assoc]

/-- Replace the oldest gate in a wire by the affine form `α`. -/
def _root_.Det3Five.Wire.subst (p : Wire n (k+1)) (α : Form n) : Wire n k :=
  ⟨if wLast k p.taps then plus p.raw α else p.raw, wInit k p.taps⟩

theorem subst_eval (p : Wire n (k+1)) (α : Form n) (x : W n) (g : W (k+1))
    (hg : wLast k g = val α x) : (p.subst α).eval x (wInit k g) = p.eval x g := by
  unfold Wire.subst Wire.eval
  rw [dot_split, hg]
  cases wLast k p.taps <;> simp [val_plus, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-- Remove the oldest gate, replacing its value by `α` everywhere. -/
def elim : {k : Nat} → Circuit n (k+1) → Form n → Circuit n k
  | 0, .gate _ _ _, _ => .empty
  | _+1, .gate C a b, α => .gate (elim C α) (a.subst α) (b.subst α)

/-- Value of the oldest gate. -/
def first : {k : Nat} → Circuit n (k+1) → W n → Bool
  | 0, .gate _ a b, x => a.eval x () && b.eval x ()
  | _+1, .gate C _ _, x => first C x

/-- Wires of the oldest gate (they see no earlier gates). -/
def firstWires : {k : Nat} → Circuit n (k+1) → Wire n 0 × Wire n 0
  | 0, .gate _ a b => (a, b)
  | _+1, .gate C _ _ => firstWires C

theorem first_eq (C : Circuit n (k+1)) (x : W n) :
    first C x = ((firstWires C).1.eval x () && (firstWires C).2.eval x ()) := by
  induction k with
  | zero => match C with | .gate _ a b => rfl
  | succ k ih => match C with | .gate C _ _ => exact ih C

theorem wire0_eval (p : Wire n 0) (x : W n) (g : W 0) : p.eval x g = val p.raw x := by
  simp [Wire.eval, dot]

theorem last_run (C : Circuit n (k+1)) (x : W n) : wLast k (C.run x) = first C x := by
  induction k with
  | zero => match C with | .gate C a b => cases h : C.run x; simp [Circuit.run, wLast, first, h]
  | succ k ih => match C with | .gate C a b => exact ih C

theorem elim_run (C : Circuit n (k+1)) (α : Form n) (x : W n) (h : first C x = val α x) :
    (elim C α).run x = wInit k (C.run x) := by
  induction k with
  | zero => match C with | .gate _ _ _ => rfl
  | succ k ih =>
    match C with
    | .gate C a b =>
      have h' : first C x = val α x := h
      have hl : wLast k (C.run x) = val α x := by rw [last_run]; exact h'
      simp only [elim, Circuit.run, ih C h', wInit, subst_eval _ _ _ _ hl]

/-- Agreement with `f` on `T` using `k` AND gates. -/
def Comp (n k : Nat) (f : W n → Bool) (T : W n → Prop) : Prop :=
  ∃ (C : Circuit n k) (p : Wire n k), ∀ x, T x → p.eval x (C.run x) = f x

theorem comp_elim {f : W n → Bool} {T : W n → Prop} (C : Circuit n (k+1)) (p : Wire n (k+1))
    (hc : ∀ x, T x → p.eval x (C.run x) = f x) (α : Form n) (hα : ∀ x, T x → first C x = val α x) :
    Comp n k f T := by
  refine ⟨elim C α, p.subst α, fun x hx => ?_⟩
  have hl : wLast k (C.run x) = val α x := by rw [last_run]; exact hα x hx
  rw [elim_run C α x (hα x hx), subst_eval p α x _ hl]
  exact hc x hx

theorem comp_mono {f : W n → Bool} {T U : W n → Prop} (h : ∀ x, U x → T x) :
    Comp n k f T → Comp n k f U := by
  rintro ⟨C, p, hc⟩; exact ⟨C, p, fun x hx => hc x (h x hx)⟩

/-- The six pieces of a gate `A*B`: on each, `A*B` is the given affine form. -/
def pieces (A B : Form n) : List (Form n × Bool × Form n) :=
  [(A, false, nilForm n), (A, true, B), (B, false, nilForm n), (B, true, A),
   (plus A B, false, A), (plus A B, true, nilForm n)]

theorem val_nil (x : W n) : val (nilForm n) x = false := by simp [val, nilForm, dot_zero]

theorem pieces_value (A B : Form n) (x : W n) :
    ∀ q ∈ pieces A B, val q.1 x = q.2.1 → (val A x && val B x) = val q.2.2 x := by
  intro q hq hv
  simp only [pieces, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [val_nil, val_plus] at hv ⊢ <;>
    cases ha : val A x <;> cases hb : val B x <;> simp_all

/-- Every circuit for `f` on `T` gives, on each piece of its first gate, a circuit with one gate fewer. -/
theorem six_pieces {f : W n → Bool} {T : W n → Prop} (C : Circuit n (k+1)) (p : Wire n (k+1))
    (hc : ∀ x, T x → p.eval x (C.run x) = f x) :
    ∀ q ∈ pieces (firstWires C).1.raw (firstWires C).2.raw,
      Comp n k f (fun x => T x ∧ val q.1 x = q.2.1) := by
  intro q hq
  refine comp_elim C p (fun x hx => hc x hx.1) q.2.2 (fun x hx => ?_)
  rw [first_eq, wire0_eval, wire0_eval]
  exact pieces_value _ _ x q hq hx.2

/-! Wires of the next gates after eliminations. -/

/-- Wires of gate 1 (they see gate 0). -/
def secondWires : {k : Nat} → Circuit n (k+2) → Wire n 1 × Wire n 1
  | 0, .gate _ a b => (a, b)
  | _+1, .gate C _ _ => secondWires C

theorem firstWires_elim (C : Circuit n (k+2)) (α : Form n) :
    firstWires (elim C α) = ((secondWires C).1.subst α, (secondWires C).2.subst α) := by
  induction k with
  | zero => match C with | .gate (.gate _ _ _) _ _ => rfl
  | succ k ih => match C with | .gate C _ _ => exact ih C

/-- Wires of gate 2 (they see gates 0 and 1). -/
def thirdWires : {k : Nat} → Circuit n (k+3) → Wire n 2 × Wire n 2
  | 0, .gate _ a b => (a, b)
  | _+1, .gate C _ _ => thirdWires C

theorem secondWires_elim (C : Circuit n (k+3)) (α : Form n) :
    secondWires (elim C α) = ((thirdWires C).1.subst α, (thirdWires C).2.subst α) := by
  induction k with
  | zero => match C with | .gate (.gate _ _ _) _ _ => rfl
  | succ k ih => match C with | .gate C _ _ => exact ih C

end Det3Seven
