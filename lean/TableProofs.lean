import Checker

/-!
# Correctness of the truth-table operations

Every table operation of `Table.lean` is characterized through `decode`.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

theorem idx_lt (m : Nat) (x : W m) : idx m x < 2^m := by
  induction m with
  | zero => simp [idx]
  | succ m ih =>
    have := ih x.2
    cases h : x.1 <;> simp [idx, h, Nat.pow_succ] <;> omega

theorem idx_inj (m : Nat) (x y : W m) (h : idx m x = idx m y) : x = y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases x with ⟨a, x⟩; rcases y with ⟨b, y⟩
    have hx := idx_lt m x; have hy := idx_lt m y
    cases a <;> cases b <;> simp [idx] at h <;> (try omega) <;> simp [ih x y h]

def unidx : (m : Nat) → Nat → W m
  | 0, _ => ()
  | m+1, i => (decide (2^m ≤ i), unidx m (if 2^m ≤ i then i - 2^m else i))

theorem idx_unidx (m i : Nat) (h : i < 2^m) : idx m (unidx m i) = i := by
  induction m generalizing i with
  | zero => simp [Nat.pow_zero] at h; simp [idx, h]
  | succ m ih =>
    rw [Nat.pow_succ] at h
    by_cases hi : 2^m ≤ i
    · simp only [unidx, idx, hi, decide_true, if_true]; rw [ih _ (by omega)]; omega
    · simp only [unidx, idx, hi, decide_false, if_false, Bool.false_eq_true]; rw [ih _ (by omega)]; omega

theorem idx_zero (m : Nat) : idx m (zero m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [idx, zero, ih]

theorem decode_false (m t : Nat) (y : W m) : decode (m+1) t (false, y) = decode m t y := by
  simp [decode, idx]

theorem decode_true (m t : Nat) (y : W m) : decode (m+1) t (true, y) = decode m (half m t) y := by
  simp [decode, idx, half, Nat.testBit_shiftRight]

theorem decode_cons (m t : Nat) (x : W (m+1)) :
    decode (m+1) t x = if x.1 then decode m (half m t) x.2 else decode m t x.2 := by
  rcases x with ⟨b, y⟩; cases b
  · simp [decode_false]
  · simp [decode_true]

theorem decode_combine (m a b : Nat) (x : W (m+1)) :
    decode (m+1) (combine m a b) x = if x.1 then decode m b x.2 else decode m a x.2 := by
  rcases x with ⟨c, y⟩
  have hy := idx_lt m y
  cases c
  · simp [decode, idx, combine, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hy]
    intro h; omega
  · have : ¬ (2^m + idx m y < 2^m) := by omega
    simp [decode, idx, combine, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, this,
      Nat.add_sub_cancel_left]

theorem decode_tabulate (m : Nat) (f : W m → Bool) (x : W m) : decode m (tabulate m f) x = f x := by
  induction m with
  | zero => cases x; cases h : f () <;> simp [tabulate, decode, idx, h]
  | succ m ih =>
    rw [tabulate, decode_combine]; rcases x with ⟨b, y⟩; cases b <;> simp [ih]

theorem decode_linTT (m : Nat) (r : W m) (c : Bool) (y : W m) :
    decode m (linTT m r c) y = xor c (dot m r y) := by
  induction m generalizing c with
  | zero => cases c <;> simp [linTT, decode, idx, dot]
  | succ m ih =>
    rw [linTT, decode_combine]; rcases y with ⟨b, y⟩; rcases r with ⟨r1, r⟩
    have hf : decode m (linTT m r c ^^^ (2^(2^m) - 1)) y = !decode m (linTT m r c) y := by
      simp [decode, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, idx_lt]
    cases b <;> cases r1 <;> simp [ih, hf, dot, Bool.xor_assoc]

theorem decode_mux (m s a b : Nat) (y : W m) :
    decode m (mux s a b) y = if decode m s y then decode m b y else decode m a y := by
  simp only [decode, mux, Nat.testBit_xor, Nat.testBit_and]
  cases Nat.testBit s (idx m y) <;> cases Nat.testBit a (idx m y) <;> cases Nat.testBit b (idx m y) <;> rfl

theorem hyp_app_true (m : Nat) (ℓ : W (m+1)) (c : Bool) (h : ℓ.1 = true) (y : W m) :
    (hyp m ℓ c).app y = (xor c (dot m ℓ.2 y), y) := by
  conv => lhs; rw [hyp.eq_def]; dsimp only
  rw [if_pos h]
  show add (m+1) (c, zero m) ((headCols m ℓ.2).app y) = _
  rw [headCols_app]; show (xor c (dot m ℓ.2 y), add m (zero m) y) = _; rw [add_zero_left]

theorem hyp_app_false (m : Nat) (ℓ : W (m+2)) (c : Bool) (h : ℓ.1 = false) (b : Bool) (y : W m) :
    (hyp (m+1) ℓ c).app (b, y) = (b, (hyp m ℓ.2 c).app y) := by
  conv => lhs; rw [hyp.eq_def]; dsimp only
  rw [if_neg (by simp [h])]
  show add (m+2) (false, (hyp m ℓ.2 c).1) ((liftCols (hyp m ℓ.2 c).2).app (b, y)) = _
  rw [liftCols_app]; cases b <;> rfl

theorem hyp_app_zero (ℓ : W 1) (c : Bool) (h : ℓ.1 = false) (y : W 0) :
    (hyp 0 ℓ c).app y = (false, ()) := by
  conv => lhs; rw [hyp.eq_def]; dsimp only
  rw [if_neg (by simp [h])]; rfl

theorem decode_restrict (m t : Nat) (ℓ : W (m+1)) (c : Bool) (y : W m) :
    decode m (restrict m t ℓ c) y = decode (m+1) t ((hyp m ℓ c).app y) := by
  induction m generalizing t with
  | zero =>
    cases h : ℓ.1
    · rw [hyp_app_zero ℓ c h]; unfold restrict; rw [if_neg (by simp [h])]
      cases hb : t.testBit 0 <;> simp [decode, idx, hb]
    · rw [hyp_app_true 0 ℓ c h]; unfold restrict; rw [if_pos h, decode_mux, decode_linTT, decode_cons 0 t]
  | succ m ih =>
    cases h : ℓ.1
    · rcases y with ⟨b, y⟩
      rw [hyp_app_false m ℓ c h]; unfold restrict; rw [if_neg (by simp [h])]
      show decode (m+1) (combine m (restrict m t ℓ.2 c) (restrict m (half (m+1) t) ℓ.2 c)) (b, y) = _
      rw [decode_combine, decode_cons]
      cases b <;> simp [ih]
    · rw [hyp_app_true (m+1) ℓ c h]; unfold restrict; rw [if_pos h, decode_mux, decode_linTT, decode_cons (m+1) t]

theorem decode_shiftT (m t : Nat) (p x : W m) : decode m (shiftT m t p) x = decode m t (add m p x) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rcases p with ⟨a, p⟩; rcases x with ⟨b, x⟩
    simp only [shiftT]
    cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rw [decode_combine, decode_cons] <;>
      cases b <;> simp [ih, add]

/-! ## Spectrum and counts -/

theorem total_neg (n : Nat) (f : W n → Int) : total n (fun x => -f x) = -total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem zipWith_map_map (l : List α) (f : β → β → β) (g h : α → β) :
    List.zipWith f (l.map g) (l.map h) = l.map (fun x => f (g x) (h x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem spec_eq (m t : Nat) :
    spec m t = (worlds m).map (fun a => total m (fun x => sign (decode m t x) * chr a x)) := by
  induction m generalizing t with
  | zero => simp [spec, worlds, total, decode, idx, chr, dot, sign]
  | succ m ih =>
    rw [spec, ih, ih, zipWith_map_map, zipWith_map_map, worlds, List.map_append, List.map_map, List.map_map]
    congr 1
    · apply List.map_congr_left; intro a _
      simp only [Function.comp, total, decode_false, decode_true, chr, dot, Bool.false_and, Bool.false_xor]
    · apply List.map_congr_left; intro a _
      simp only [Function.comp, total, decode_false, decode_true, chr, dot, Bool.false_and, Bool.false_xor,
        Bool.true_and, Bool.true_xor, Bool.and_true, Bool.and_false]
      rw [show (fun x => sign (decode m (half m t) x) * sign (!dot m a x)) =
          (fun x => -(sign (decode m (half m t) x) * sign (dot m a x))) by
        funext x; cases dot m a x <;> simp [sign]]
      rw [total_neg]; omega

def ind' (b : Bool) : Int := if b then 1 else 0

theorem cnt_eq (m : Nat) (p : W m → Bool) : (cnt m p : Int) = total m (fun x => ind (p x)) := by
  induction m with
  | zero => cases h : p () <;> simp [cnt, total, ind, h]
  | succ m ih => simp [cnt, total, ih]

/-! ## Extensionality for masked tables -/

theorem testBit_big (t i n : Nat) (ht : t < 2^n) (hi : n ≤ i) : t.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) hi))

theorem table_zero (m t : Nat) (ht : t < 2^(2^m)) (h : ∀ x, decode m t x = false) : t = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < 2^m
  · have := h (unidx m i); rwa [decode, idx_unidx m i hi] at this
  · exact testBit_big t i _ ht (by omega)

theorem table_full (m t : Nat) (ht : t < 2^(2^m)) (h : ∀ x, decode m t x = true) : t = full m := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [full, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 2^m
  · have := h (unidx m i); rw [decode, idx_unidx m i hi] at this; simp [this, hi]
  · rw [testBit_big t i _ ht (by omega)]; simp [hi]

theorem decode_full (m : Nat) (x : W m) : decode m (full m) x = true := by
  simp [decode, full, Nat.testBit_two_pow_sub_one, idx_lt]

theorem decode_zero_table (m : Nat) (x : W m) : decode m 0 x = false := by simp [decode]

theorem decode_mod (m t : Nat) (x : W m) : decode m (t % 2^(2^m)) x = decode m t x := by
  simp [decode, Nat.testBit_mod_two_pow, idx_lt]

/-! ## Linear structures -/

theorem add_zero_r (n : Nat) (a : W n) : add n a (zero n) = a := by
  induction n with
  | zero => rfl
  | succ n ih => show (xor a.1 false, add n a.2 (zero n)) = a; rw [ih, Bool.xor_false]; rfl

theorem lsTest_eq (m t : Nat) (h : W m) : lsTestW m t (worlds m) h = isLS (decode m t) [] h := by
  have hz : add m h (zero m) = h := add_zero_r m h
  have h0 := all_worlds m (zero m)
  unfold lsTestW isLS
  simp only [inT, List.all_nil, Bool.not_true, Bool.false_or]
  generalize decode m t = f
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.or_eq_true]
  constructor
  · intro H
    cases hc : (f h != f (zero m))
    · left; intro x hx; have := H x hx; rw [hc] at this; revert this
      cases f (add m h x) <;> cases f x <;> simp
    · right; intro x hx; have := H x hx; rw [hc] at this; revert this
      cases f (add m h x) <;> cases f x <;> simp
  · rintro (H | H) x hx
    · have e0 := H _ h0; rw [hz] at e0
      have := H x hx
      revert e0 this; cases f h <;> cases f (zero m) <;> cases f (add m h x) <;> cases f x <;> simp
    · have e0 := H _ h0; rw [hz] at e0
      have := H x hx
      revert e0 this; cases f h <;> cases f (zero m) <;> cases f (add m h x) <;> cases f x <;> simp

theorem lsC_eq (m t : Nat) : (lsC m t : Int) = lsCount (decode m t) [] := by
  unfold lsC lsCount; rw [cnt_eq]; congr 1; funext h; rw [lsTest_eq]; simp [inL]

/-! ## Normal form modulo affine functions -/

theorem decode_norm (m t : Nat) (x : W m) :
    decode m (norm m t) x = xor (decode m t x) (val (normForm m t) x) := by
  unfold norm; rw [decode_mod]; simp only [decode, Nat.testBit_xor]; rw [← decode, ← decode, decode_linTT]
  simp only [val]; cases dot m (normForm m t).bits x <;> cases (normForm m t).const <;> rfl

theorem norm_lt (m t : Nat) : norm m t < 2^(2^m) := Nat.mod_lt _ (Nat.pos_pow_of_pos _ (by omega))

theorem rvec_affine (m t : Nat) (α : Form m) (hα : ∀ x, decode m t x = val α x) :
    rvec m t α.const = α.bits := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    have h1 := hα (true, zero m)
    simp only [decode, idx, if_true] at h1
    rw [idx_zero] at h1
    simp only [Nat.add_zero] at h1
    have h2 : ∀ y, decode m t y = val (trim α) y := fun y => by
      have := hα (false, y); rw [decode_false] at this; rw [this, val_cons]; simp
    show (xor (t.testBit (2^m)) α.const, rvec m t α.const) = α.bits
    have e : rvec m t α.const = α.bits.2 := ih t (trim α) h2
    rw [e, h1]; simp only [val, dot, dot_zero_right, Bool.xor_false, Bool.and_true]
    rcases α with ⟨⟨b, bs⟩, c⟩; simp [Bool.xor_assoc]

/-- An affine table normalizes to `0`. -/
theorem norm_affine (m t : Nat) (α : Form m) (hα : ∀ x, decode m t x = val α x) : norm m t = 0 := by
  have hc : t.testBit 0 = α.const := by
    have := hα (zero m)
    rw [show decode m t (zero m) = t.testBit 0 by simp only [decode, idx_zero]] at this
    rw [this]; simp [val, dot_zero_right]
  have hf : normForm m t = α := by
    unfold normForm; rw [hc, rvec_affine m t α hα]
  apply table_zero m _ (norm_lt m t)
  intro x; rw [decode_norm, hf, hα]; simp

end Det3Seven
