import MaskRecovery

namespace Det3Five
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery

/-- An arbitrary affine signal on the original inputs and all preceding gates. -/
structure Wire (n k : Nat) where
  raw : Form n
  taps : W k

def Wire.eval (p : Wire n k) (x : W n) (g : W k) :=
  xor (val p.raw x) (dot k p.taps g)

def Wire.plus (p q : Wire n k) : Wire n k :=
  ⟨FrozenShells.plus p.raw q.raw, add k p.taps q.taps⟩

theorem wirePlus (p q : Wire n k) (x : W n) (g : W k) :
    (p.plus q).eval x g = xor (p.eval x g) (q.eval x g) := by
  simp only [Wire.plus, Wire.eval, val_plus, dot_add]
  generalize val p.raw x = a; generalize val q.raw x = b
  generalize dot k p.taps g = c; generalize dot k q.taps g = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

inductive Circuit (n : Nat) : Nat → Type
  | empty : Circuit n 0
  | gate : Circuit n k → Wire n k → Wire n k → Circuit n (k+1)

def Circuit.run : Circuit n k → W n → W k
  | .empty, _ => ()
  | .gate C a b, x =>
    let g := C.run x
    (a.eval x g && b.eval x g, g)

def Wire.tail (p : Wire n (k+1)) : Wire n k := ⟨p.raw, p.taps.2⟩

def invariant : Circuit n k → W n → Bool
  | .empty, _ => true
  | .gate C a b, h => invariant C h && !(dot n a.raw.bits h) && !(dot n b.raw.bits h)

theorem eval_translate (p : Wire n k) (x h : W n) (g : W k) :
    p.eval (add n h x) g = xor (dot n p.raw.bits h) (p.eval x g) := by
  simp [Wire.eval, val, dot_right, Bool.xor_assoc]

theorem invariant_run (C : Circuit n k) (x h : W n) (hi : invariant C h = true) :
    C.run (add n h x) = C.run x := by
  induction C with
  | empty => rfl
  | gate C a b ih =>
    simp only [invariant, Bool.and_eq_true, Bool.not_eq_true'] at hi
    simp [Circuit.run, ih hi.1.1, eval_translate, hi.1.2, hi.2]

theorem invariant_zero (C : Circuit n k) : invariant C (zero n) = true := by
  induction C <;> simp [invariant, dot_zero_right, *]

/-- Walsh expansion of the last gate. Every path is retained, even when its weight is zero. -/
abbrev Term (n : Nat) := W n × Int

def scale (v : Int) (ts : List (Term n)) := ts.map fun t => (t.1, v*t.2)

def expand : Circuit n k → Wire n k → List (Term n)
  | .empty, p => [(p.raw.bits, sign p.raw.const)]
  | .gate C a b, p =>
    let q := p.tail
    let e := p.taps.1
    scale (if e then 1 else 2) (expand C q) ++
    scale (if e then 1 else 0) (expand C (q.plus a)) ++
    scale (if e then 1 else 0) (expand C (q.plus b)) ++
    scale (if e then -1 else 0) (expand C ((q.plus a).plus b))

def sigma (ts : List α) (f : α → Int) : Int := (ts.map f).sum

theorem sigma_append (s t : List α) (f : α → Int) :
    sigma (s++t) f = sigma s f + sigma t f := by
  induction s with
  | nil => simp [sigma]
  | cons a s ih => simpa [sigma, Int.add_assoc] using congrArg (fun z => f a + z) ih

theorem sigma_scale (v : Int) (ts : List (Term n)) (f : W n → Int) :
    sigma (scale v ts) (fun t => t.2 * f t.1) = v * sigma ts (fun t => t.2 * f t.1) := by
  induction ts with
  | nil => simp [sigma, scale]
  | cons t ts ih => simpa [scale, sigma, Int.mul_add, Int.mul_assoc] using (congrArg (fun z => v * (t.2 * f t.1) + z) ih)

theorem sigma_ignore_scale (v : Int) (ts : List (Term n)) (f : W n → Int) :
    sigma (scale v ts) (fun t => f t.1) = sigma ts (fun t => f t.1) := by
  simp [scale, sigma, List.map_map, Function.comp_def]

theorem local_weighted (e z a b : Bool) (t : Int) :
    (if e then 1 else 2) * (t * sign z) +
    (if e then 1 else 0) * (t * sign (xor z a)) +
    (if e then 1 else 0) * (t * sign (xor z b)) +
    (if e then -1 else 0) * (t * sign (xor (xor z a) b)) =
    (t*2) * sign (xor z (e && (a && b))) := by
  cases e <;> cases z <;> cases a <;> cases b <;> simp [sign] <;> omega

theorem eval_gate (p : Wire n (k+1)) (x : W n) (g : W k) (v : Bool) :
    p.eval x (v,g) = xor (p.tail.eval x g) (p.taps.1 && v) := by
  simp [Wire.eval, Wire.tail, dot, Bool.xor_left_comm, Bool.xor_comm, Bool.xor_assoc]

theorem weighted (C : Circuit n k) (p : Wire n k) (x : W n) :
    sigma (expand C p) (fun t => t.2 * chr t.1 x) = (2:Int)^k * sign (p.eval x (C.run x)) := by
  induction C with
  | empty => simp [expand, sigma, chr, Wire.eval, Circuit.run, dot, val, signMul, Int.mul_comm]
  | gate C a b ih =>
    simp only [expand, sigma_append, sigma_scale _ _ (fun a => chr a x), ih, wirePlus, Circuit.run, eval_gate, Int.pow_succ]
    exact local_weighted .. 

theorem local_unweighted (z a b : Bool) (t : Int) :
    t * sign z + t * sign (xor z a) + t * sign (xor z b) + t * sign (xor (xor z a) b) =
    if !a && !b then (t*4)*sign z else 0 := by
  cases z <;> cases a <;> cases b <;> simp [sign] <;> omega

theorem unweighted (C : Circuit n k) (p : Wire n k) (x : W n) :
    sigma (expand C p) (fun t => chr t.1 x) =
    if invariant C x then (4:Int)^k * chr p.raw.bits x else 0 := by
  induction C with
  | empty => simp [expand, sigma, invariant]
  | gate C a b ih =>
    simp only [expand, sigma_append, sigma_ignore_scale _ _ (fun a => chr a x), ih]
    simp only [invariant, Wire.plus, FrozenShells.plus, chr, dot_add, Wire.tail, Int.pow_succ]
    cases e : invariant C x <;> simp only [e, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true, Int.add_zero]
    exact local_unweighted ..


def det (x : W 9) : Bool :=
  let (a,b,c,d,e,f,g,h,i,_) := x
  xor (xor (xor (a && e && i) (a && f && h)) (xor (b && d && i) (b && f && g)))
      (xor (c && d && h) (c && e && g))

theorem det_bias : total 9 (fun x => sign (det x)) = 176 := by decide +kernel

def word : (n : Nat) → Nat → W n
  | 0, _ => ()
  | n+1, a => (a.testBit 0, word n (a/2))

/-- A quadratic derivative is determined by its values on words of weight at most two. -/
def probes : List (W 9) :=
  (List.range 9).flatMap fun i => (List.range 9).map fun j => word 9 ((2^i) ||| (2^j))

def detects (h x : W 9) := xor (xor (det (add 9 h x)) (det x)) (det h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked_directions : (worlds 9).all (fun h =>
    decide (h = zero 9) || probes.any (detects h)) = true := by decide +kernel

theorem no_invariance (C : Circuit 9 k) (p : Wire 9 k)
    (hc : ∀ x, p.eval x (C.run x) = det x) (h : W 9) (hi : invariant C h = true) :
    h = zero 9 := by
  by_cases hz : h = zero 9
  · exact hz
  have ok := List.all_eq_true.mp checked_directions h (all_worlds 9 h)
  simp [hz] at ok
  obtain ⟨x, _, hx⟩ := ok
  have change (y : W 9) : det (add 9 h y) = xor (dot 9 p.raw.bits h) (det y) := by
    rw [← hc, invariant_run C _ _ hi, eval_translate, hc]
  have ez := change (zero 9)
  have az : add 9 h (zero 9) = h := by rw [add_comm, add_zero_left]
  have dz : det (zero 9) = false := rfl
  rw [az, dz, Bool.xor_false] at ez
  unfold detects at hx
  rw [change, ez] at hx
  cases ed : dot 9 p.raw.bits h <;> cases ex : det x <;> simp [ed, ex] at hx

theorem sigma_total (ts : List α) (f : α → W n → Int) :
    total n (fun x => sigma ts (fun t => f t x)) = sigma ts (fun t => total n (f t)) := by
  induction ts with
  | nil => simp [sigma, total_zero]
  | cons a ts ih =>
    change total n (fun x => f a x + sigma ts (fun t => f t x)) = _
    rw [total_add, ih]
    rfl

def zeroTerms (ts : List (Term n)) := ts.filter fun t => decide (t.1 = zero n)

theorem integrate (ts : List (Term n)) (f : Term n → Int) :
    total n (fun x => sigma ts (fun t => f t * chr t.1 x)) =
    many n * sigma (zeroTerms ts) f := by
  have eval (t : Term n) :
      total n (fun x => f t * chr t.1 x) = if t.1 = zero n then many n * f t else 0 := by
    rw [total_scale]
    have e := identity_spectrum n t.1
    unfold walsh at e
    rw [e]
    split <;> simp [Int.mul_comm]
  rw [sigma_total ts (fun t x => f t * chr t.1 x)]
  simp only [eval]
  induction ts with
  | nil => simp [sigma, zeroTerms]
  | cons a ts ih =>
    by_cases ha : a.1 = zero n
    · simpa [sigma, zeroTerms, ha, Int.mul_add] using congrArg (fun z => many n * f a + z) ih
    · simpa [sigma, zeroTerms, ha] using ih

def amplitudes : Nat → List Int
  | 0 => [-1, 1]
  | k+1 => let d := amplitudes k
           0 :: d ++ d.map (fun v => -v) ++ d.map (fun v => 2*v)

theorem admissible_scale (v w : Int) (hv : v=0 ∨ v=1 ∨ v= -1 ∨ v=2)
    (hw : w ∈ amplitudes k) : v*w ∈ amplitudes (k+1) := by
  rcases hv with rfl|rfl|rfl|rfl <;> simp [amplitudes, hw]
  · exact Or.inr (Or.inr (Or.inl ⟨w, hw, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))

theorem admissible (C : Circuit n k) (p : Wire n k) (t : Term n)
    (h : t ∈ expand C p) : t.2 ∈ amplitudes k := by
  induction C generalizing t with
  | empty =>
    simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at h
    subst t
    cases p.raw.const <;> simp [amplitudes,sign]
  | @gate j C a b ih =>
    have scaled (v : Int) (q : Wire n _) (hv : v=0 ∨ v=1 ∨ v= -1 ∨ v=2)
        (hm : t ∈ scale v (expand C q)) : t.2 ∈ amplitudes (j+1) := by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact admissible_scale v u.2 hv (ih q u hu)
    simp only [expand, List.mem_append] at h
    rcases h with ((m|m)|m)|m <;> exact scaled _ _ (by cases p.taps.1 <;> decide) m


theorem sigma_ones (ts : List α) : sigma ts (fun _ => 1) = (ts.length : Int) := by
  induction ts with
  | nil => rfl
  | cons a ts ih => change 1 + sigma ts _ = _; rw [ih]; simp; omega

def allowed : List Int := [0,1,-1,2,-2,4,-4,8,-8,16,-16,32,-32]

theorem weights_five (w : Int) (hw : w ∈ amplitudes 5) : w ∈ allowed := by
  have hf : (amplitudes 5).all (fun z => decide (z ∈ allowed)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hf _ hw)

theorem no_eleven (u v : Int) (hu : u ∈ allowed) (hv : v ∈ allowed) : u+v ≠ 11 := by
  have hf : allowed.all (fun a => allowed.all (fun b => decide (a+b ≠ 11))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hf u hu) v hv)

/-- With full input dependence, the bias of a five-gate output divided by 16
is a sum of two signed powers of two (allowing zero). -/
theorem five_bias (C : Circuit 9 5) (p : Wire 9 5)
    (full : ∀ h, invariant C h = true → h = zero 9) :
    ∃ u ∈ allowed, ∃ v ∈ allowed, total 9 (fun x => sign (p.eval x (C.run x))) = 16*(u+v) := by
  let ts := expand C p
  let zs := zeroTerms ts
  have unsigned (x : W 9) :
      sigma ts (fun t => (1:Int)*chr t.1 x) = (1024:Int)*hits (zero 9) x := by
    simp only [Int.one_mul, ts, unweighted]
    by_cases hx : x = zero 9
    · subst x; rw [invariant_zero]; simp [hits, chr, dot_zero_right, sign]
    · have hz : invariant C x = false := by
        cases he : invariant C x
        · rfl
        · exact False.elim (hx (full x he))
      have hr : zero 9 ≠ x := Ne.symm hx
      simp [hz, hits, hr]
  have count := congrArg (total 9) (funext unsigned)
  rw [integrate ts (fun _ => 1), total_scale, diagonal, sigma_ones] at count
  change 512 * (zs.length : Int) = 1024 * 1 at count
  have two : zs.length = 2 := by omega
  have e := congrArg (total 9) (funext (weighted C p))
  simp only [total_scale] at e
  rw [integrate (expand C p) Prod.snd] at e
  change 512 * sigma zs Prod.snd = 32 * total 9 (fun x => sign (p.eval x (C.run x))) at e
  have sum : total 9 (fun x => sign (p.eval x (C.run x))) = 16 * sigma zs Prod.snd := by omega
  have mem (t : Term 9) (ht : t ∈ zs) : t.2 ∈ allowed :=
    weights_five _ (admissible C p t (List.mem_filter.mp ht).1)
  cases hs : zs with
  | nil => simp [hs] at two
  | cons u tail =>
    cases ht : tail with
    | nil => simp [hs, ht] at two
    | cons v rest =>
      have hr : rest = [] := by simpa [hs, ht] using two
      subst rest
      have hu := mem u (by simp [hs, ht])
      have hv := mem v (by simp [hs, ht])
      exact ⟨u.2, hu, v.2, hv, by simpa [hs, ht, sigma] using sum⟩

theorem no_five (C : Circuit 9 5) (p : Wire 9 5)
    (hc : ∀ x, p.eval x (C.run x) = det x) : False := by
  obtain ⟨u, hu, v, hv, e⟩ := five_bias C p (no_invariance C p hc)
  simp only [hc, det_bias] at e
  exact no_eleven u v hu hv (by omega)

/-- A circuit may ignore an extra gate. -/
theorem pad (C : Circuit n k) (p : Wire n k) (h : k ≤ j) :
    ∃ (D : Circuit n j) (q : Wire n j), ∀ x, q.eval x (D.run x) = p.eval x (C.run x) := by
  induction h with
  | refl => exact ⟨C, p, fun _ => rfl⟩
  | step _ ih =>
    obtain ⟨D,q,hq⟩ := ih
    exact ⟨.gate D q q, ⟨q.raw, (false, q.taps)⟩, fun x => by
      simpa [Circuit.run, Wire.eval, dot] using hq x⟩

/-- Multiplicative complexity lower bound with arbitrary affine inputs, constants and fan-out. -/
theorem determinant_requires_six (C : Circuit 9 k) (p : Wire 9 k)
    (hc : ∀ x, p.eval x (C.run x) = det x) : 6 ≤ k := by
  by_cases low : k ≤ 5
  · obtain ⟨D,q,hq⟩ := pad C p low
    exact False.elim (no_five D q (fun x => (hq x).trans (hc x)))
  · omega

#print axioms determinant_requires_six
end Det3Five
