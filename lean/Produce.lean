import Checker

/-!
# Producing the certificate (untrusted)

A memoized search collects every refuted subproblem into `B`; a breadth-first search over the
generators builds the symmetry table `S`. Nothing here is used by the proof except through
`certOK produceB produceS = true`, which is re-checked by `Checker.lean`.
-/

namespace Det3Seven
open FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five

abbrev PM := StateM (Std.HashMap Key Bool)

/-- Memoized refuter: `false` means refuted (and the fact is recorded). -/
def Qp : Nat → Nat → Nat → PM Bool
  | k, m, t => do
    let t' := norm m t
    if t' == 0 then return true
    if let some r := (← get)[(m, k, t')]? then return r
    let r ← match k, m with
      | 0, _ => pure false
      | _+1, 0 => pure true
      | k+1, m+1 => do
        if !walshOK (m+1) (k+1) t' then pure false else
        let mut gs : List (W (m+1)) := []
        let mut found := false
        for ℓ in worlds (m+1) do
          if found then break
          if isZero (m+1) ℓ then continue
          if (← Qp k m (restrict m t' ℓ false)) then
            if (← Qp k m (restrict m t' ℓ true)) then
              if gs.any (fun g => gs.contains (add (m+1) g ℓ)) then found := true
              gs := ℓ :: gs
        pure found
    modify (·.insert (m, k, t') r)
    return r

def goodP (n k t : Nat) (a : W (n+1)) : PM Bool := do
  let b0 ← Qp k n (restrict n t a false)
  let b1 ← Qp k n (restrict n t a true)
  return b0 && b1

/-- Mirror of `orbitOK`, evaluating every query with `Qp`. -/
def orbitP (o : Nat × Nat) : PM Unit := do
  let cs := cells0 o
  let mut dead := false
  for c in cs do
    if !(← Qp 5 8 c.t) then dead := true
  if dead then return
  let mut strict : List (Cell 8 × Nat) := []
  for c in cs do
    if !(← Qp 4 8 c.t) then
      let mut tab := 0
      for a in worlds 8 do
        if !isZero 8 a then
          if (← goodP 7 4 c.t a) then tab := tab ||| 1 <<< idx 8 a
      strict := (c, tab) :: strict
  let G1 := (allVecs 1).filter fun u => strict.all fun (c, tab) =>
    let a := lin1 c u
    !isZero 8 a && decode 8 tab a
  for u in G1 do
    for u' in G1 do
      if vord u < vord u' && vord u' < vord (vadd u u') && G1.contains (vadd u u') then
        for c in cs do
          let P1 := (((wireOf u).subst c.G).pullW c.φ).raw
          let P2 := (((wireOf u').subst c.G).pullW c.φ).raw
          if nondeg P1.bits P2.bits then
            for d in piecesCells 7 c.t P1 P2 do
              if !(← Qp 3 7 d.t) then
                for a in worlds 7 do
                  if !isZero 7 a then
                    let _ ← goodP 6 3 d.t a

def produceB : Std.HashSet Key := Id.run do
  let ((), memo) := (REPS.forM orbitP).run {}
  let mut B : Std.HashSet Key := {}
  for (key, r) in memo.toList do
    if !r then B := B.insert key
  return B

/-- Breadth-first search from each representative; generators are involutions, so the word
`g :: w` maps `pull_g P` to wherever `w` maps `P`. -/
def produceS : Std.HashMap Nat (Nat × List Nat) := Id.run do
  let mut S : Std.HashMap Nat (Nat × List Nat) := {}
  let mut o := 0
  for r in REPS do
    let a := word 9 r.1
    let b := word 9 r.2
    S := S.insert (spaceKey a b) (o, [])
    let mut frontier : List (W 9 × W 9 × List Nat) := [(a, b, [])]
    while !frontier.isEmpty do
      let mut next := []
      for (a, b, w) in frontier do
        let mut i := 0
        for g in gens do
          let a' := (genAff g).2.pull a
          let b' := (genAff g).2.pull b
          let key := spaceKey a' b'
          if !S.contains key then
            S := S.insert key (o, i :: w)
            next := (a', b', i :: w) :: next
          i := i + 1
      frontier := next
    o := o + 1
  return S

def refuteAll : Bool := certOK produceB produceS

end Det3Seven
