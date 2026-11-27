import Pull

/-!
# Truth tables as natural numbers

A function `W m → Bool` is stored as a `Nat` whose bit `idx m x` is its value at `x`
(`idx` follows the order of `worlds m`: first coordinate = most significant index bit).
Bits at positions `≥ 2^m` are ignored by `decode`, so no operation needs to keep tables masked.
All operations are structural in `m`, which keeps their correctness proofs short.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

def idx : (m : Nat) → W m → Nat
  | 0, _ => 0
  | m+1, x => (if x.1 then 2^m else 0) + idx m x.2

def decode (m t : Nat) (x : W m) : Bool := t.testBit (idx m x)

/-- Second half of a `W (m+1)` table (the values at `(true, y)`). -/
def half (m t : Nat) : Nat := t >>> 2^m
/-- Table of `(b, y) ↦ if b then g y else f y` from tables of `f`, `g` on `W m`. -/
def combine (m a b : Nat) : Nat := a % 2^(2^m) ||| b <<< 2^m

def tabulate : (m : Nat) → (W m → Bool) → Nat
  | 0, f => if f () then 1 else 0
  | m+1, f => combine m (tabulate m (fun y => f (false, y))) (tabulate m (fun y => f (true, y)))

/-- Table of `y ↦ c ⊕ dot r y`. -/
def linTT : (m : Nat) → W m → Bool → Nat
  | 0, _, c => if c then 1 else 0
  | m+1, r, c =>
    let a := linTT m r.2 c
    combine m a (if r.1 then a ^^^ (2^(2^m) - 1) else a)

/-- Bitwise `if s then b else a`. -/
def mux (s a b : Nat) : Nat := a ^^^ ((a ^^^ b) &&& s)

/-- Table of the restriction of `t` along `hyp m ℓ c` (the hyperplane `dot ℓ x = c`). -/
def restrict : (m : Nat) → Nat → W (m+1) → Bool → Nat
  | m, t, ℓ, c =>
    if ℓ.1 then mux (linTT m ℓ.2 c) t (half m t)
    else match m with
      | 0 => if t.testBit 0 then 1 else 0
      | m+1 => combine m (restrict m t ℓ.2 c) (restrict m (half (m+1) t) ℓ.2 c)

/-- Table of `x ↦ f (p + x)`. -/
def shiftT : (m : Nat) → Nat → W m → Nat
  | 0, t, _ => t
  | m+1, t, p =>
    let a := shiftT m t p.2
    let b := shiftT m (half m t) p.2
    if p.1 then combine m b a else combine m a b

/-- Walsh spectrum `a ↦ Σ_x sign (f x) * chr a x`, listed in `worlds` order. -/
def spec : (m : Nat) → Nat → List Int
  | 0, t => [sign (t.testBit 0)]
  | m+1, t =>
    let s0 := spec m t
    let s1 := spec m (half m t)
    List.zipWith (· + ·) s0 s1 ++ List.zipWith (· - ·) s0 s1

/-- Count of `x` with `p x`. -/
def cnt : (m : Nat) → (W m → Bool) → Nat
  | 0, p => if p () then 1 else 0
  | m+1, p => cnt m (fun y => p (false, y)) + cnt m (fun y => p (true, y))

def unitW : (m : Nat) → List (W m)
  | 0 => []
  | m+1 => (true, zero m) :: (unitW m).map (fun u => (false, u))

def full (m : Nat) : Nat := 2^(2^m) - 1

/-! ## Normal form modulo affine functions -/

/-- Linear part making the normalized table vanish on unit vectors. -/
def rvec : (m : Nat) → Nat → Bool → W m
  | 0, _, _ => ()
  | m+1, t, c => (xor (t.testBit (2^m)) c, rvec m t c)

def normForm (m t : Nat) : Form m := ⟨rvec m t (t.testBit 0), t.testBit 0⟩

/-- `decode (norm m t) = decode t ⊕ val (normForm m t)`, masked. -/
def norm (m t : Nat) : Nat := (t ^^^ linTT m (normForm m t).bits (normForm m t).const) % 2^(2^m)

/-! ## Signed binary term counts -/

/-- Fewest terms `±2^i` (`i ≤ cap`) with sum `n`, assuming `2^e ∣ n` (search over digit choices). -/
def mintAux : (d e : Nat) → Int → Nat
  | 0, e, n => n.natAbs / 2^e
  | d+1, e, n =>
    if n = 0 then 0
    else if n % 2^(e+1) = 0 then mintAux d (e+1) n
    else 1 + min (mintAux d (e+1) (n - 2^e)) (mintAux d (e+1) (n + 2^e))

def mint (cap : Nat) (n : Int) : Nat := mintAux cap 0 n

/-- Lower bound on the number of amplitudes summing to `n`; capped near `±2^(cap+3)` so that the
Lipschitz property `L (n + z) ≤ L n + 1` holds on all of `Int` (checked by `decide`). -/
def lowTerms (cap : Nat) (n : Int) : Nat :=
  let B := 2^(cap+3)
  if n.natAbs ≤ B then min (mint cap n) ((B + 1 - n.natAbs + 2^cap - 1) / 2^cap) else 0

/-! ## Linear structures -/

/-- `h` is a linear structure: the derivative `x ↦ f (h + x) ⊕ f x` is constant, i.e. equal to its value
`f h ⊕ f 0` at `0`. `ws` lists all points; it is passed in so that it is built once per table. -/
def lsTestW (m t : Nat) (ws : List (W m)) (h : W m) : Bool :=
  let c := decode m t h != decode m t (zero m)
  ws.all fun x => (decode m t (add m h x) != decode m t x) == c

def lsC (m t : Nat) : Nat := cnt m (lsTestW m t (worlds m))

/-- Walsh test: necessary for `t` to be computable with `k ≥ 1` AND gates (only used for `k ≤ 5`). -/
def walshOK (m k t : Nat) : Bool :=
  !(k ≤ 5) ||
  let d : Int := 2^m
  let ts := (spec m t).map (fun w => 2^k * w)
  ts.all (fun v => v % d == 0) &&
  (let need := (ts.map (fun v => lowTerms k (v / d))).foldl max 0
   need * 2^m ≤ 4^k || need * 2^m ≤ 4^k * lsC m t)

end Det3Seven
