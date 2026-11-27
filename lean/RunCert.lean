import Produce

/-! Executable: evaluates the hypothesis `refuteAll` natively, with timings. -/
open Det3Seven

def stage (name : String) (act : Unit → IO String) : IO Unit := do
  let t ← IO.monoMsNow
  let r ← act ()
  IO.println s!"{name}: {r}  ({(← IO.monoMsNow) - t} ms)"

def main (args : List String) : IO Unit := do
  let B ← IO.lazyPure fun _ => produceB
  stage "facts produced" fun _ => pure s!"{B.size}"
  let S ← IO.lazyPure fun _ => produceS
  stage "symmetry table" fun _ => pure s!"{S.size} spaces"
  stage "verifyAll" fun _ => pure s!"{verifyAll B}"
  stage "symOK" fun _ => pure s!"{symOK S}"
  for o in REPS do
    stage s!"orbit {o}" fun _ => pure s!"{orbitOK B o}"
  if args.length > 100 then IO.println "unused"
