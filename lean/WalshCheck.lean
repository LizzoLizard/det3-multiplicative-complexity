import TableProofs
import Lip

/-!
# Soundness of the Walsh test

`walsh_sound`: if `decode m t` has a circuit with `k ≥ 1` AND gates, then `walshOK m k t = true`.
The term-count bound uses `lowTerms`, whose Lipschitz property is checked by `decide`.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

theorem two_pow_pos (n : Nat) : (0:Int) < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

def isAmp (k : Nat) (z : Int) : Prop := z = 0 ∨ ∃ i, i ≤ k ∧ (z = 2^i ∨ z = -2^i)

theorem amplitudes_isAmp (k : Nat) (z : Int) (h : z ∈ amplitudes k) : isAmp k z := by
  induction k generalizing z with
  | zero =>
    simp [amplitudes] at h
    rcases h with rfl | rfl
    · exact Or.inr ⟨0, Nat.le_refl _, Or.inr (by decide)⟩
    · exact Or.inr ⟨0, Nat.le_refl _, Or.inl (by decide)⟩
  | succ k ih =>
    simp only [amplitudes, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with ((rfl | hd) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · exact Or.inl rfl
    · rcases ih z hd with h0 | ⟨i, hi, h⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, by omega, h⟩
    · rcases ih w hw with rfl | ⟨i, hi, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, Or.inr rfl⟩
      · exact Or.inr ⟨i, by omega, Or.inl (by simp)⟩
    · rcases ih w hw with rfl | ⟨i, hi, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i+1, by omega, Or.inl (by rw [Int.pow_succ]; exact Int.mul_comm _ _)⟩
      · exact Or.inr ⟨i+1, by omega, Or.inr (by rw [Int.pow_succ]; rw [Int.mul_neg, Int.mul_comm])⟩

theorem isAmp_mem (k : Nat) (z : Int) (h : isAmp k z) : z ∈ ampList k := by
  rcases h with rfl | ⟨i, hi, rfl | rfl⟩
  · simp [ampList]
  · simp only [ampList, List.mem_cons, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨i, by omega, by simp⟩
  · simp only [ampList, List.mem_cons, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨i, by omega, by simp⟩

theorem isAmp_bound (k : Nat) (z : Int) (h : isAmp k z) : -(2:Int)^k ≤ z ∧ z ≤ (2:Int)^k := by
  have hp : ∀ i, i ≤ k → (2:Int)^i ≤ 2^k := fun i hi => by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hi
    have e1 : ((2^i : Nat) : Int) = (2:Int)^i := Int.natCast_pow 2 i
    have e2 : ((2^k : Nat) : Int) = (2:Int)^k := Int.natCast_pow 2 k
    rw [← e1, ← e2]; exact Int.ofNat_le.mpr this
  have h0 : (0:Int) ≤ 2^k := Int.le_of_lt (two_pow_pos _)
  rcases h with rfl | ⟨i, hi, rfl | rfl⟩
  · omega
  · have := hp i hi; have : (0:Int) ≤ 2^i := Int.le_of_lt (two_pow_pos _); omega
  · have := hp i hi; have : (0:Int) ≤ 2^i := Int.le_of_lt (two_pow_pos _); omega

theorem lowTerms_out (k : Nat) (n : Int) (h : ¬ n.natAbs ≤ 2^(k+3)) : lowTerms k n = 0 := by
  simp [lowTerms, h]

theorem lowTerms_lip (k : Nat) (h1 : 1 ≤ k) (h6 : k ≤ 5) (n z : Int) (hz : isAmp k z) :
    lowTerms k (z + n) ≤ lowTerms k n + 1 := by
  have hb := isAmp_bound k z hz
  have hm := isAmp_mem k z hz
  have hpk : ((2^k : Nat) : Int) = (2:Int)^k := Int.natCast_pow 2 k
  by_cases hn : -(((2^(k+3) + 2^k : Nat)) : Int) ≤ n ∧ n ≤ ((2^(k+3) + 2^k : Nat) : Int)
  · have hc := lipCheck_ok k h1 h6
    simp only [lipCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
    have := hc (n + ((2^(k+3) + 2^k : Nat) : Int)).toNat (by omega) z hm
    rwa [show (((n + ((2^(k+3) + 2^k : Nat) : Int)).toNat : Nat) : Int) - ((2^(k+3) + 2^k : Nat) : Int) = n by
      omega] at this
  · have : ¬ (z + n).natAbs ≤ 2^(k+3) := by
      intro h; apply hn; omega
    rw [lowTerms_out k _ this]; omega

theorem lowTerms_zero (k : Nat) : lowTerms k 0 = 0 := by
  cases k <;> simp [lowTerms, mint, mintAux]

theorem lowTerms_sum (k : Nat) (h1 : 1 ≤ k) (h6 : k ≤ 5) (zs : List Int) (hz : ∀ z ∈ zs, z ∈ amplitudes k) :
    lowTerms k zs.sum ≤ zs.length := by
  induction zs with
  | nil => simp [lowTerms_zero]
  | cons z zs ih =>
    simp only [List.sum_cons, List.length_cons]
    have := lowTerms_lip k h1 h6 zs.sum z (amplitudes_isAmp k z (hz z (List.mem_cons_self _ _)))
    have := ih (fun w hw => hz w (List.mem_cons_of_mem _ hw))
    omega

theorem foldl_max_mul (l : List Nat) (acc c M : Nat) (hacc : acc * c ≤ M) (h : ∀ e ∈ l, e * c ≤ M) :
    l.foldl max acc * c ≤ M := by
  induction l generalizing acc with
  | nil => simpa
  | cons e l ih =>
    apply ih
    · rw [Nat.max_def]; split
      · exact h e (List.mem_cons_self _ _)
      · exact hacc
    · exact fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem Lsize_nil (m : Nat) : Lsize ([] : List (Form m)) = 2^m := by
  have : Lsize ([] : List (Form m)) = total m (fun _ => 1) := by simp [Lsize, inL, ind]
  rw [this, total_const]; simp [many]

theorem walsh_sound (m k t : Nat) (hk : 1 ≤ k) (hc : Comp m k (decode m t) (fun _ => True)) :
    walshOK m k t = true := by
  unfold walshOK
  by_cases h6 : k ≤ 5
  case neg => simp [h6]
  have key : ∀ v ∈ spec m t, ∃ zs : List Int, (∀ z ∈ zs, z ∈ amplitudes k) ∧
      (zs.length : Int) * 2^m ≤ 4^k * (lsC m t : Int) ∧ 2^k * v = 2^m * zs.sum := by
    intro v hv
    rw [spec_eq] at hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    have hc' : Comp m k (decode m t) (fun x => inT ([] : List (Form m)) x = true) :=
      comp_mono (fun _ _ => trivial) hc
    obtain ⟨zs, h1, h2, h3⟩ := comp_spectrum hc' (zero m) (by simp [inT]) a
    refine ⟨zs, h1, ?_, ?_⟩
    · rw [lsC_eq, ← Lsize_nil m]; exact h2
    · rw [← Lsize_nil m, ← h3]; congr 1; simp [WT, inT, ind]
  have hpos : (2:Int)^m ≠ 0 := Int.ne_of_gt (two_pow_pos _)
  simp only [h6, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_map, beq_iff_eq]
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨zs, _, _, he⟩ := key v hv
    rw [he]; exact Int.mul_emod_right _ _
  · right
    apply foldl_max_mul _ 0 _ _ (by simp)
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨zs, hz, hl, he⟩ := key v hv
    rw [he, Int.mul_ediv_cancel_left _ hpos]
    have hs := lowTerms_sum k hk h6 zs hz
    have : ((lowTerms k zs.sum * 2^m : Nat) : Int) ≤ ((4^k * lsC m t : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
      have : ((lowTerms k zs.sum : Nat) : Int) ≤ zs.length := Int.ofNat_le.mpr hs
      have h2m : (0:Int) ≤ 2^m := Int.le_of_lt (two_pow_pos _)
      calc ((lowTerms k zs.sum : Nat) : Int) * ((2:Nat):Int)^m ≤ (zs.length : Int) * 2^m :=
            Int.mul_le_mul_of_nonneg_right this (by simpa using h2m)
        _ ≤ _ := by simpa using hl
    exact Int.ofNat_le.mp this

end Det3Seven
