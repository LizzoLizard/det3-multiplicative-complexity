/-
  ChallengeDefs.lean: the definitions used in the statements of `Challenge.lean`.

  No imports (Lean core only). This file and `Challenge.lean` are the trusted part:
  a reader only needs to check that these definitions mean what they say.
-/

namespace Det3MCChallenge

/-- Bit vectors of length `n`, as nested pairs `(x₀, (x₁, (…, ())))`. -/
def W : Nat → Type
  | 0 => Unit
  | n+1 => Bool × W n

/-- Inner product over GF(2): `u · v = ⊕ᵢ uᵢ vᵢ`. -/
def dot : (n : Nat) → W n → W n → Bool
  | 0, _, _ => false
  | n+1, u, v => xor (u.1 && v.1) (dot n u.2 v.2)

/-- An affine function of the `n` circuit inputs `x` and the `k` earlier gate outputs `g`:
    `x, g ↦ (a · x) ⊕ c ⊕ (b · g)`. XOR gates, constants and fan-out are free, so every
    wire of an XOR-AND circuit is of this form. -/
structure Wire (n k : Nat) where
  a : W n
  c : Bool
  b : W k

def Wire.eval (p : Wire n k) (x : W n) (g : W k) : Bool :=
  xor (xor (dot n p.a x) p.c) (dot k p.b g)

/-- An XOR-AND circuit on `n` inputs with `k` AND gates. Gate `i` is the AND of two affine
    functions of the inputs and of gates `0, …, i-1`. -/
inductive Circuit (n : Nat) : Nat → Type
  | empty : Circuit n 0
  | gate : Circuit n k → Wire n k → Wire n k → Circuit n (k+1)

/-- The outputs of all AND gates on input `x`, newest first. -/
def Circuit.run : Circuit n k → W n → W k
  | .empty, _ => ()
  | .gate C l r, x =>
    let g := C.run x
    (l.eval x g && r.eval x g, g)

/-- The determinant over GF(2) of the matrix `[[a, b, c], [d, e, f], [g, h, i]]`. -/
def det (x : W 9) : Bool :=
  let (a, b, c, d, e, f, g, h, i, _) := x
  xor (xor (xor (a && e && i) (a && f && h)) (xor (b && d && i) (b && f && g)))
      (xor (c && d && h) (c && e && g))

/-- The circuit `C` with output wire `p` computes `F`. -/
def Computes (C : Circuit n k) (p : Wire n k) (F : W n → Bool) : Prop :=
  ∀ x, p.eval x (C.run x) = F x

/-- Every XOR-AND circuit computing `det` has at least `m` AND gates. -/
def DetNeedsAtLeast (m : Nat) : Prop :=
  ∀ (k : Nat) (C : Circuit 9 k) (p : Wire 9 k), Computes C p det → m ≤ k

/-- Some XOR-AND circuit with `k` AND gates computes `det`. -/
def DetHasCircuit (k : Nat) : Prop :=
  ∃ (C : Circuit 9 k) (p : Wire 9 k), Computes C p det

end Det3MCChallenge
