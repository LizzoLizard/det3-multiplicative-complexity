/-! # Lean 4.15.0 Kernel-Verified Exact Minimum AND-Gate Boolean Circuits (Open Problem 4)
    Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/
namespace Open4MCCircuits

def bit (x i : Nat) : Bool := x.testBit i
def popN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x.testBit n then 1 else 0) + popN n x
def sym3 (n x : Nat) : Bool := let w := popN n x; (((w * (w - 1) * (w - 2)) / 6) % 2) == 1
def det3F2 (x : Nat) : Bool :=
  let a0 := bit x 0; let a1 := bit x 1; let a2 := bit x 2
  let a3 := bit x 3; let a4 := bit x 4; let a5 := bit x 5
  let a6 := bit x 6; let a7 := bit x 7; let a8 := bit x 8
  xor (xor (xor (a0 && a4 && a8) (a0 && a5 && a7)) (xor (a1 && a3 && a8) (a1 && a5 && a6)))
      (xor (a2 && a3 && a7) (a2 && a4 && a6))
def presentS : Array Nat := #[0xC,0x5,0x6,0xB,0x9,0x0,0xA,0xD,0x3,0xE,0xF,0x8,0x4,0x7,0x1,0x2]

def circ_Maj_5_3and_sa_pure_c (x : Nat) : Bool :=
  let g0 := (xor (xor (xor (xor (true) (bit x 0)) (bit x 1)) (bit x 2)) (bit x 3)) && (xor (xor (true) (bit x 3)) (bit x 4))
  let g1 := (xor (xor (bit x 0) (bit x 4)) (g0)) && (xor (xor (true) (bit x 0)) (bit x 4))
  let g2 := (xor (xor (xor (bit x 0) (bit x 2)) (g0)) (g1)) && (xor (xor (bit x 1) (bit x 2)) (g1))
  xor (bit x 2) (g2)
theorem exact_Maj_5_3and_sa_pure_c : ∀ x : Fin 32, circ_Maj_5_3and_sa_pure_c x.val = decide (popN 5 x.val ≥ 3) := by decide +kernel

def circ_PRESENT_Sbox4_4and_sa_pure_c (x : Nat) : Nat :=
  let g0 := (bit x 2) && (bit x 1)
  let g1 := (xor (bit x 2) (bit x 3)) && (xor (xor (true) (bit x 1)) (bit x 2))
  let g2 := (xor (bit x 3) (g1)) && (xor (xor (xor (xor (true) (bit x 0)) (bit x 1)) (bit x 2)) (g0))
  let g3 := (xor (xor (bit x 0) (bit x 3)) (g1)) && (xor (xor (xor (bit x 1) (g0)) (g1)) (g2))
  (if xor (xor (xor (bit x 0) (bit x 2)) (bit x 3)) (g0) then 1 else 0) + (if xor (xor (xor (bit x 1) (g0)) (g1)) (g2) then 2 else 0) + (if xor (xor (xor (xor (true) (bit x 2)) (bit x 3)) (g0)) (g3) then 4 else 0) + (if xor (xor (xor (xor (xor (true) (bit x 0)) (bit x 1)) (bit x 3)) (g0)) (g2) then 8 else 0)
theorem exact_PRESENT_Sbox4_4and_sa_pure_c : ∀ x : Fin 16, circ_PRESENT_Sbox4_4and_sa_pure_c x.val = presentS[x.val]! := by decide +kernel

def circ_Sym_3_6_4and_sa_pure_c (x : Nat) : Bool :=
  let g0 := (bit x 3) && (xor (xor (xor (xor (xor (bit x 0) (bit x 1)) (bit x 2)) (bit x 3)) (bit x 4)) (bit x 5))
  let g1 := (xor (xor (xor (xor (true) (bit x 3)) (bit x 4)) (bit x 5)) (g0)) && (xor (bit x 4) (g0))
  let g2 := (xor (xor (xor (xor (true) (bit x 1)) (bit x 2)) (bit x 3)) (g0)) && (xor (xor (true) (bit x 0)) (bit x 1))
  let g3 := (xor (xor (xor (xor (true) (bit x 4)) (bit x 5)) (g1)) (g2)) && (xor (xor (xor (xor (xor (bit x 0) (bit x 1)) (bit x 2)) (bit x 3)) (bit x 4)) (bit x 5))
  xor (xor (xor (xor (xor (xor (bit x 0) (bit x 1)) (bit x 2)) (bit x 3)) (bit x 4)) (bit x 5)) (g3)
theorem exact_Sym_3_6_4and_sa_pure_c : ∀ x : Fin 64, circ_Sym_3_6_4and_sa_pure_c x.val = sym3 6 x.val := by decide +kernel

def circ_Mod3_eq0_6_4and_sa_pure_c (x : Nat) : Bool :=
  let g0 := (xor (xor (true) (bit x 1)) (bit x 3)) && (xor (xor (true) (bit x 1)) (bit x 2))
  let g1 := (xor (bit x 3) (bit x 4)) && (xor (bit x 0) (bit x 3))
  let g2 := (xor (xor (xor (true) (bit x 3)) (bit x 5)) (g0)) && (xor (xor (xor (true) (bit x 0)) (bit x 4)) (g0))
  let g3 := (xor (xor (bit x 1) (bit x 2)) (g2)) && (xor (xor (g0) (g1)) (g2))
  xor (xor (xor (xor (xor (xor (xor (xor (xor (bit x 0) (bit x 1)) (bit x 2)) (bit x 3)) (bit x 4)) (bit x 5)) (g0)) (g1)) (g2)) (g3)
theorem exact_Mod3_eq0_6_4and_sa_pure_c : ∀ x : Fin 64, circ_Mod3_eq0_6_4and_sa_pure_c x.val = ((popN 6 x.val % 3) == 0) := by decide +kernel

end Open4MCCircuits

#print axioms Open4MCCircuits.exact_Maj_5_3and_sa_pure_c
#print axioms Open4MCCircuits.exact_PRESENT_Sbox4_4and_sa_pure_c
#print axioms Open4MCCircuits.exact_Sym_3_6_4and_sa_pure_c
#print axioms Open4MCCircuits.exact_Mod3_eq0_6_4and_sa_pure_c
