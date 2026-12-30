
/-! Appended by `check.sh` to a copy of each file: every declaration of that file may use only the standard axioms. -/

open Lean Elab Command in
run_cmd liftTermElabM do
  let ok := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  for (name, _) in (← getEnv).constants.map₂.toList do
    n := n + 1
    for a in ← collectAxioms name do
      unless ok.contains a do throwError "{name} depends on {a}"
  if n = 0 then throwError "no declarations found"
  logInfo m!"AUDIT PASSED: {n} declarations, standard axioms only"
