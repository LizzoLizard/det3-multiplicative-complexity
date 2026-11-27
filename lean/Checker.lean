import Table
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# The certificate checker for `MC(det3) ≥ 7`

`certOK B S = true` is the single computational hypothesis of the final theorem. Its inputs:

* `B` — a set of claimed facts `(m, k, t)`: "the function with table `t` on `W m` has no circuit with
  `k` AND gates". `verifyAll B` re-checks every fact by one local step that only consults facts with
  a smaller gate budget (`stepOK`): either the Walsh test fails, or every line of linear forms contains
  a form one of whose hyperplane restrictions is a fact of `B`.
* `S` — for each 2-dim space of first-gate forms, a word in the symmetries of `det` moving it to one of
  14 representatives.

Neither input needs to be trusted: how they were found (see `Produce.lean`) plays no role in the proof.
The top level then rules out a 6-gate circuit: gate 0 is moved to a representative; the gate-0 pieces
give 6 cells; on each the remaining gates must pass the facts in `B`; gate 1's wire vector must lie in a
set `G1`, and for every line of `G1` the 36 gate-1 pieces force gate 2 into a set `G2` with no line.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

abbrev Key := Nat × Nat × Nat

/-- Is "no `k`-gate circuit for table `t` on `W m`" one of the claimed facts? (queried up to affine terms) -/
def memB (B : Std.HashSet Key) (m k t : Nat) : Bool := B.contains (m, k, norm m t)

/-- A set of nonzero forms containing no line `{a, b, a+b}`. -/
def lineFree (gs : List (W n)) : Bool := gs.all fun a => gs.all fun b => !gs.contains (add n a b)

/-- One local justification of the fact `(m, k, t)`. -/
def stepOK (B : Std.HashSet Key) : Key → Bool
  | (m, k, t) =>
    let t' := norm m t
    t' != 0 && match k, m with
      | 0, _ => true
      | _+1, 0 => false
      | k+1, m+1 =>
        !walshOK (m+1) (k+1) t' ||
        lineFree ((worlds (m+1)).filter fun ℓ => !isZero (m+1) ℓ &&
          !(memB B m k (restrict m t' ℓ false) || memB B m k (restrict m t' ℓ true)))

def verifyAll (B : Std.HashSet Key) : Bool := B.toList.all (stepOK B)

/-! ## Wire vectors -/

/-- Linear part of a wire with `j` taps: coefficients of the 9 inputs and of the `j` earlier gates. -/
abbrev Vec (j : Nat) := W 9 × W j
def wireOf (u : Vec j) : Wire 9 j := ⟨⟨u.1, false⟩, u.2⟩
def vadd (u v : Vec j) : Vec j := (add 9 u.1 v.1, add j u.2 v.2)
def vord (u : Vec j) : Nat := idx 9 u.1 + 2^9 * idx j u.2
def allVecs (j : Nat) : List (Vec j) := (worlds 9).flatMap fun x => (worlds j).map fun t => (x, t)

def nondeg (a b : W n) : Bool := !isZero n a && !isZero n b && !isZero n (add n a b)

/-! ## Cells -/

/-- A hyperplane cell `dot ℓ x = v` of the parent, the parent's table restricted to it (`t`), and the
affine form `G` (in parent coordinates) that the newest placed gate equals on it. -/
structure Cell (n : Nat) where
  ℓ : W (n+1)
  v : Bool
  t : Nat
  G : Form (n+1)

def Cell.φ (c : Cell n) : Aff n (n+1) := hyp n c.ℓ c.v

/-- The six pieces of the gate `P * Q` on a parent with table `t`. -/
def piecesCells (n t : Nat) (P Q : Form (n+1)) : List (Cell n) :=
  (pieces P Q).map fun q => ⟨q.1.bits, xor q.2.1 q.1.const, restrict n t q.1.bits (xor q.2.1 q.1.const), q.2.2⟩

def detT : Nat := tabulate 9 det

def REPS : List (Nat × Nat) :=
  [(1,2),(10,19),(1,10),(1,16),(10,68),(84,163),(1,84),(10,20),(1,20),(10,84),(1,160),(10,258),(10,275),(10,96)]

def repForms (o : Nat × Nat) : Form 9 × Form 9 := (⟨word 9 o.1, false⟩, ⟨word 9 o.2, false⟩)

/-- Gate-0 cells for representative `o` (canonical gate `R1 * R2`). -/
def cells0 (o : Nat × Nat) : List (Cell 8) := piecesCells 8 detT (repForms o).1 (repForms o).2

/-- Linear part, on a gate-0 cell, of a wire seeing gate 0. -/
def lin1 (c : Cell 8) (u : Vec 1) : W 8 := (((wireOf u).subst c.G).pullW c.φ).raw.bits

/-- Linear part, on a gate-1 cell `d` inside gate-0 cell `c`, of a wire seeing gates 0 and 1. -/
def lin2 (c : Cell 8) (d : Cell 7) (w : Vec 2) : W 7 :=
  (((((wireOf w).subst c.G).pullW c.φ).subst d.G).pullW d.φ).raw.bits

/-- Form `a` on a cell with table `t` is good for a gate with `k` gates after it: no hyperplane
restriction along `a` is a fact with budget `k`. -/
def goodF (B : Std.HashSet Key) (n k t : Nat) (a : W (n+1)) : Bool :=
  !(memB B n k (restrict n t a false) || memB B n k (restrict n t a true))

/-- Gate 1 is the canonical product `U1 * U2`; gate 2 must avoid every line. -/
def level2 (B : Std.HashSet Key) (cs : List (Cell 8)) (u1 u2 : Vec 1) : Bool :=
  let sub : List (Cell 8 × Cell 7) := cs.flatMap fun c =>
    let P1 := (((wireOf u1).subst c.G).pullW c.φ).raw
    let P2 := (((wireOf u2).subst c.G).pullW c.φ).raw
    if nondeg P1.bits P2.bits then (piecesCells 7 c.t P1 P2).map (c, ·) else []
  let strict := sub.filter fun cd => memB B 7 3 cd.2.t
  let G2 := (allVecs 2).filter fun w => strict.all fun cd =>
    let a := lin2 cd.1 cd.2 w
    !isZero 7 a && goodF B 6 3 cd.2.t a
  G2.all fun w => G2.all fun w' => !G2.contains (vadd w w')

/-- No 6-gate circuit whose gate 0 is the canonical product for representative `o`. -/
def orbitOK (B : Std.HashSet Key) (o : Nat × Nat) : Bool :=
  let cs := cells0 o
  nondeg (repForms o).1.bits (repForms o).2.bits &&
  (cs.any (fun c => memB B 8 5 c.t) ||
   let strict := cs.filter fun c => memB B 8 4 c.t
   let G1 := (allVecs 1).filter fun u => strict.all fun c =>
     let a := lin1 c u
     !isZero 8 a && goodF B 7 4 c.t a
   !strict.isEmpty && G1.all fun u => G1.all fun u' =>
     !(vord u < vord u' && vord u' < vord (vadd u u') && G1.contains (vadd u u')) || level2 B cs u u')

/-! ## Symmetries of `det` -/

/-- Matrix with column `s` (for `s = s0, s0+1, …`) the word with bit mask `f s`. -/
def mkMat (f : Nat → Nat) : (m s0 : Nat) → Mat m 9
  | 0, _ => ()
  | m+1, s0 => (word 9 (f s0), mkMat f m (s0+1))

/-- Input `3r + c` is entry `(r, c)`. Generators: row and column transvections, and transpose. -/
def gens : List (Nat → Nat) :=
  let pairs := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
  -- row i += row j : column (r,c) ↦ e_(r,c) + [r = j] e_(i,c)
  (pairs.map fun (i, j) => fun s => 2^s + if s / 3 = j then 2^(3*i + s % 3) else 0) ++
  -- col i += col j : column (r,c) ↦ e_(r,c) + [c = j] e_(r,i)
  (pairs.map fun (i, j) => fun s => 2^s + if s % 3 = j then 2^(3*(s/3) + i) else 0) ++
  [fun s => 2^(3*(s % 3) + s / 3)]

def genAff (g : Nat → Nat) : Aff 9 9 := (zero 9, mkMat g 9 0)

def gensOK : Bool := gens.all fun g => (worlds 9).all fun x => det ((genAff g).app x) == det x

/-- Pull a pair of forms back along a word of generators (applied left to right). -/
def pullWord (ws : List Nat) (a : W 9) : W 9 :=
  ws.foldl (fun a i => match gens[i]? with | some g => (genAff g).2.pull a | none => a) a

def tripleOf (r1 r2 : W 9) : List (W 9) := [r1, r2, add 9 r1 r2]

/-- `(a, b)` is moved by its word onto a basis of the representative's space. -/
def symFits (S : Std.HashMap Nat (Nat × List Nat)) (key : Nat) (a b : W 9) : Bool :=
  match S[key]? with
  | some (o, ws) =>
    match REPS[o]? with
    | some r =>
      let T := tripleOf (word 9 r.1) (word 9 r.2)
      T.contains (pullWord ws a) && T.contains (pullWord ws b) && pullWord ws a != pullWord ws b
    | none => false
  | none => false

/-- Canonical key of the space spanned by `a, b` (only used to look up `S`). -/
def spaceKey (a b : W 9) : Nat :=
  let l := [idx 9 a, idx 9 b, idx 9 (add 9 a b)]
  let lo := l.foldl min 1024
  let hi := l.foldl max 0
  lo * 2^20 + hi

def symOK (S : Std.HashMap Nat (Nat × List Nat)) : Bool :=
  gensOK && (worlds 9).all fun a => (worlds 9).all fun b =>
    !nondeg a b || symFits S (spaceKey a b) a b

/-- The computational hypothesis. -/
def certOK (B : Std.HashSet Key) (S : Std.HashMap Nat (Nat × List Nat)) : Bool :=
  verifyAll B && symOK S && REPS.all (orbitOK B)

end Det3Seven
