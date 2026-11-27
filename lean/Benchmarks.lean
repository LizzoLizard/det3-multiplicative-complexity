import Det3Five
import Open4_MC_Circuits

namespace P4Benchmarks
open FrozenShells FreezeMovies CandyKnots CollisionLaw Det3Five

def packed : (n : Nat) → W n → Nat
  | 0, _ => 0
  | n+1, x => (if x.1 then 1 else 0) + 2 * packed n x.2

def wire (raw taps : Nat) : Wire n k :=
  ⟨⟨word n raw, false⟩, word k taps⟩

theorem test_cube {a b : W n → Bool}
    (h : (worlds n).all (fun x => a x == b x) = true) (x : W n) : a x = b x := by
  exact beq_iff_eq.mp (List.all_eq_true.mp h x (all_worlds n x))

/-- Cofactor expansion. In a tap mask the newest gate is bit zero. -/
def detCircuit : Circuit 9 9 :=
  let c := Circuit.empty (n := 9)
  let c := c.gate (wire 16 0) (wire 256 0)
  let c := c.gate (wire 32 0) (wire 128 0)
  let c := c.gate (wire 1 0) (wire 0 3)
  let c := c.gate (wire 8 0) (wire 256 0)
  let c := c.gate (wire 32 0) (wire 64 0)
  let c := c.gate (wire 2 0) (wire 0 3)
  let c := c.gate (wire 8 0) (wire 128 0)
  let c := c.gate (wire 16 0) (wire 64 0)
  c.gate (wire 4 0) (wire 0 3)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem det_upper (x : W 9) : (wire 0 73).eval x (detCircuit.run x) = det x := by
  apply test_cube (a := fun y => (wire 0 73).eval y (detCircuit.run y)) (b := det)
  decide +kernel

/-- Eight-AND circuit sharing the three 2 × 2 minors of the bottom two rows in five AND gates:
    p1 = d*h, p2 = e*g, p3 = f*(g^h^i), p4 = (d^e^f)*i, p5 = (d^f)*(h^i),
    followed by a*(p1^p4^p5) ^ b*(p1^p3^p5) ^ c*(p1^p2). -/
def detCircuit8 : Circuit 9 8 :=
  let c := Circuit.empty (n := 9)
  let c := c.gate (wire 8 0) (wire 128 0)
  let c := c.gate (wire 16 0) (wire 64 0)
  let c := c.gate (wire 32 0) (wire 448 0)
  let c := c.gate (wire 56 0) (wire 256 0)
  let c := c.gate (wire 40 0) (wire 384 0)
  let c := c.gate (wire 1 0) (wire 0 19)
  let c := c.gate (wire 2 0) (wire 0 42)
  c.gate (wire 4 0) (wire 0 96)

theorem det_upper_eight (x : W 9) : (wire 0 7).eval x (detCircuit8.run x) = det x := by
  apply test_cube (a := fun y => (wire 0 7).eval y (detCircuit8.run y)) (b := det)
  decide +kernel

theorem same_det (x : W 9) : det x = Open4MCCircuits.det3F2 (packed 9 x) := by
  apply test_cube (a := det) (b := fun y => Open4MCCircuits.det3F2 (packed 9 y))
  decide +kernel

def maj7 (x : W 7) := decide (Open4MCCircuits.popN 7 (packed 7 x) ≥ 4)
def sym37 (x : W 7) := Open4MCCircuits.sym3 7 (packed 7 x)

/-- The three majority carries for the triples (a,b,c), (d,e,f) and (a+b+c,d+e+f,g).
Each carry is an affine form plus the output of one AND. -/
def carries : Circuit 7 3 :=
  let c := Circuit.empty (n := 7)
  let c := c.gate (wire 3 0) (wire 5 0)
  let c := c.gate (wire 24 0) (wire 40 0)
  c.gate (wire 63 0) (wire 71 0)

def majCircuit := carries.gate (wire 9 6) (wire 6 5)
def symCircuit := carries.gate (wire 127 0) (wire 14 7)

theorem maj_upper (x : W 7) : (wire 1 9).eval x (majCircuit.run x) = maj7 x := by
  apply test_cube (a := fun y => (wire 1 9).eval y (majCircuit.run y)) (b := maj7)
  decide +kernel

theorem sym_upper (x : W 7) : (wire 0 1).eval x (symCircuit.run x) = sym37 x := by
  apply test_cube (a := fun y => (wire 0 1).eval y (symCircuit.run y)) (b := sym37)
  decide +kernel

/-- Guard for small circuits using the signed sum of any affine output shift. -/
theorem three_gate_bias (C : Circuit 7 3) (p : Wire 7 3) :
    ∃ j : Int, total 7 (fun x => sign (p.eval x (C.run x))) = 16*j := by
  have e := congrArg (total 7) (funext (weighted C p))
  rw [integrate (expand C p) Prod.snd, total_scale] at e
  let j := sigma (zeroTerms (expand C p)) Prod.snd
  change 128 * j = 8 * total 7 (fun x => sign (p.eval x (C.run x))) at e
  exact ⟨j, by omega⟩

theorem four_of_bias (f : W 7 → Bool) (C : Circuit 7 k) (p : Wire 7 k)
    (hc : ∀ x, p.eval x (C.run x) = f x) (off : Wire 7 3)
    (bad : ∀ j : Int, total 7 (fun x => sign (xor (f x) (off.eval x (zero 3)))) ≠ 16*j)
    (raw : ∀ x g, off.eval x g = off.eval x (zero 3)) : 4 ≤ k := by
  by_cases low : k ≤ 3
  · obtain ⟨D,q,hq⟩ := pad C p low
    obtain ⟨j,hj⟩ := three_gate_bias D (q.plus off)
    have eq (x : W 7) : (q.plus off).eval x (D.run x) = xor (f x) (off.eval x (zero 3)) := by
      rw [wirePlus, hq, hc, raw x (D.run x)]
    simp only [eq] at hj
    exact False.elim (bad j hj)
  · omega

theorem pure_wire (m : Nat) (x : W 7) (g : W 3) :
    (wire m 0).eval x g = (wire m 0).eval x (zero 3) := by
  change xor _ (dot 3 (zero 3) g) = xor _ (dot 3 (zero 3) (zero 3))
  rw [dot_zero, dot_zero]

theorem maj_lower (C : Circuit 7 k) (p : Wire 7 k)
    (hc : ∀ x, p.eval x (C.run x) = maj7 x) : 4 ≤ k := by
  apply four_of_bias maj7 C p hc (wire 1 0) _ (pure_wire 1)
  have e : total 7 (fun x => sign (xor (maj7 x) ((wire 1 0).eval x (zero 3)))) = 40 := by decide +kernel
  intro j; rw [e]; omega

theorem sym_lower (C : Circuit 7 k) (p : Wire 7 k)
    (hc : ∀ x, p.eval x (C.run x) = sym37 x) : 4 ≤ k := by
  apply four_of_bias sym37 C p hc (wire 0 0) _ (pure_wire 0)
  have e : total 7 (fun x => sign (xor (sym37 x) ((wire 0 0).eval x (zero 3)))) = 56 := by decide +kernel
  intro j; rw [e]; omega

#print axioms same_det
#print axioms det_upper
#print axioms det_upper_eight
#print axioms maj_upper
#print axioms maj_lower
#print axioms sym_upper
#print axioms sym_lower
end P4Benchmarks
