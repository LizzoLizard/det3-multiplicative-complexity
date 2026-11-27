import WalshOn

/-!
# Pulling circuits back along affine maps

`Mat m n`: a linear map `W m → W n` given by its columns. `Aff m n = offset × Mat`.
A circuit on `W n` composed with an affine map `φ : W m → W n` is again a circuit (same gates) on `W m`
(`comp_pull`). This covers both restriction to a hyperplane (via `hyp`) and input symmetries.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

def Mat : Nat → Nat → Type
  | 0, _ => Unit
  | m+1, n => W n × Mat m n

def Mat.app : {m : Nat} → Mat m n → W m → W n
  | 0, _, _ => zero n
  | _+1, M, y => add n (if y.1 then M.1 else zero n) (Mat.app M.2 y.2)

/-- Transpose action on linear forms: `dot F (M y) = dot (M.pull F) y`. -/
def Mat.pull : {m : Nat} → Mat m n → W n → W m
  | 0, _, _ => ()
  | _+1, M, F => (dot n F M.1, Mat.pull M.2 F)

theorem dot_comm' (n : Nat) (a b : W n) : dot n a b = dot n b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot]; rw [ih, Bool.and_comm]

theorem dot_app (M : Mat m n) (F : W n) (y : W m) : dot n F (M.app y) = dot m (M.pull F) y := by
  induction m with
  | zero => simp [Mat.app, Mat.pull, dot_zero_right, dot]
  | succ m ih =>
    simp only [Mat.app, Mat.pull, dot, dot_right, ih]
    cases y.1 <;> simp [dot_zero_right]

def Aff (m n : Nat) := W n × Mat m n
def Aff.app (φ : Aff m n) (y : W m) : W n := add n φ.1 (φ.2.app y)

def pullForm (φ : Aff m n) (F : Form n) : Form m :=
  ⟨φ.2.pull F.bits, xor F.const (dot n F.bits φ.1)⟩

theorem val_pull (φ : Aff m n) (F : Form n) (y : W m) : val (pullForm φ F) y = val F (φ.app y) := by
  simp only [val, pullForm, Aff.app, dot_right, dot_app]
  cases dot m (φ.2.pull F.bits) y <;> cases dot n F.bits φ.1 <;> cases F.const <;> rfl

def _root_.Det3Five.Wire.pullW (φ : Aff m n) (p : Wire n k) : Wire m k := ⟨pullForm φ p.raw, p.taps⟩

theorem pullW_eval (φ : Aff m n) (p : Wire n k) (y : W m) (g : W k) :
    (p.pullW φ).eval y g = p.eval (φ.app y) g := by
  simp [Wire.pullW, Wire.eval, val_pull]

def _root_.Det3Five.Circuit.pullC (φ : Aff m n) : Circuit n k → Circuit m k
  | .empty => .empty
  | .gate C a b => .gate (C.pullC φ) (a.pullW φ) (b.pullW φ)

theorem pullC_run (φ : Aff m n) (C : Circuit n k) (y : W m) : (C.pullC φ).run y = C.run (φ.app y) := by
  induction C with
  | empty => rfl
  | gate C a b ih => simp [Circuit.pullC, Circuit.run, ih, pullW_eval]

theorem comp_pull {f : W n → Bool} {T : W n → Prop} (φ : Aff m n) (hT : ∀ y, T (φ.app y)) :
    Comp n k f T → Comp m k (fun y => f (φ.app y)) (fun _ => True) := by
  rintro ⟨C, p, hc⟩
  exact ⟨C.pullC φ, p.pullW φ, fun y _ => by rw [pullW_eval, pullC_run]; exact hc _ (hT y)⟩

/-! ## Hyperplane embeddings `W m → {x ∈ W (m+1) : dot ℓ x = c}` -/

def Mat.mapCols (h : W n → W n') : {m : Nat} → Mat m n → Mat m n'
  | 0, _ => ()
  | _+1, M => (h M.1, Mat.mapCols h M.2)

theorem mapCols_app (h : W n → W n') (hz : h (zero n) = zero n')
    (hadd : ∀ a b, h (add n a b) = add n' (h a) (h b)) (M : Mat m n) (y : W m) :
    (M.mapCols h).app y = h (M.app y) := by
  induction m with
  | zero => simp [Mat.mapCols, Mat.app, hz]
  | succ m ih => simp only [Mat.mapCols, Mat.app, ih, hadd]; cases y.1 <;> simp [hz]

def unitVec (m : Nat) : W (m+1) := (true, zero m)

/-- `(h, t) ↦ (h, (false, t))`. -/
def insF0 (m : Nat) (w : W (m+1)) : W (m+2) := (w.1, ((false, w.2) : W (m+1)))

/-- Columns of `y ↦ (dot r y, y)`. -/
def headCols : (m : Nat) → W m → Mat m (m+1)
  | 0, _ => ()
  | m+1, r => ((r.1, unitVec m), (headCols m r.2).mapCols (insF0 m))

theorem headCols_app (m : Nat) (r y : W m) : (headCols m r).app y = (dot m r y, y) := by
  induction m with
  | zero => cases y; rfl
  | succ m ih =>
    simp only [headCols, Mat.app]
    rw [mapCols_app (insF0 m) (by rfl) (by intro a b; rfl), ih]
    rcases y with ⟨b, y⟩
    cases b <;> simp [unitVec, add, dot, add_zero_left, zero, insF0]

/-- Columns of `(b, y) ↦ (b, M y)`. -/
def consF (n : Nat) (w : W n) : W (n+1) := (false, w)

def liftCols (M : Mat m n) : Mat (m+1) (n+1) :=
  (((true, zero n) : W (n+1)), M.mapCols (consF n))

theorem liftCols_app (M : Mat m n) (b : Bool) (y : W m) : (liftCols M).app (b, y) = (b, M.app y) := by
  simp only [liftCols, Mat.app]
  rw [mapCols_app (consF n) (by rfl) (by intro a b; rfl)]
  cases b <;> simp [add, add_zero_left, zero, consF]

/-- Affine embedding of `W m` onto the hyperplane `dot ℓ x = c` of `W (m+1)` (for `ℓ ≠ 0`). -/
def hyp : (m : Nat) → W (m+1) → Bool → Aff m (m+1)
  | m, ℓ, c =>
    if ℓ.1 then ((c, zero m), headCols m ℓ.2)
    else match m with
      | 0 => ((false, ()), ())
      | m+1 => let φ := hyp m ℓ.2 c; ((false, φ.1), liftCols φ.2)

def isZero : (n : Nat) → W n → Bool
  | 0, _ => true
  | n+1, w => !w.1 && isZero n w.2

theorem hyp_on (m : Nat) (ℓ : W (m+1)) (c : Bool) (hl : isZero (m+1) ℓ = false) (y : W m) :
    dot (m+1) ℓ ((hyp m ℓ c).app y) = c := by
  induction m with
  | zero =>
    unfold hyp
    cases h1 : ℓ.1
    · simp [isZero, h1] at hl
    · rw [if_pos rfl]
      show dot 1 ℓ (add 1 (c, zero 0) ((headCols 0 ℓ.2).app y)) = c
      rw [headCols_app]
      show xor (ℓ.1 && xor c (dot 0 ℓ.2 y)) (dot 0 ℓ.2 (add 0 (zero 0) y)) = c
      rw [h1]; simp [dot]
  | succ m ih =>
    unfold hyp
    cases h1 : ℓ.1
    · rw [if_neg (by simp)]
      rcases y with ⟨b, y⟩
      have hl' : isZero (m+1) ℓ.2 = false := by simpa [isZero, h1] using hl
      show dot (m+2) ℓ (add (m+2) (false, (hyp m ℓ.2 c).1) ((liftCols (hyp m ℓ.2 c).2).app (b, y))) = c
      rw [liftCols_app]
      show xor (ℓ.1 && xor false b) (dot (m+1) ℓ.2 (add (m+1) (hyp m ℓ.2 c).1 ((hyp m ℓ.2 c).2.app y))) = c
      rw [h1, Bool.false_and, Bool.false_xor]; exact ih ℓ.2 hl' y
    · rw [if_pos rfl]
      show dot (m+2) ℓ (add (m+2) (c, zero (m+1)) ((headCols (m+1) ℓ.2).app y)) = c
      rw [headCols_app]
      show xor (ℓ.1 && xor c (dot (m+1) ℓ.2 y)) (dot (m+1) ℓ.2 (add (m+1) (zero (m+1)) y)) = c
      rw [h1, add_zero_left, Bool.true_and]; cases c <;> cases dot (m+1) ℓ.2 y <;> rfl

end Det3Seven
