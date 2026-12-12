import Relative
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

-- Closed under dependencies. A result with explicit premises still requires
-- mathematical review of its statement, even if this audit succeeds.
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  for (n, _) in env.constants.toList do
    if (`Relative).isPrefixOf n then
      let deps ← Lean.collectAxioms n
      for dep in deps do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "Unexpected axiom {dep} in {n}"
      total := total + 1
  if total == 0 then throwError "No declarations found"
  logInfo m!"Checked transitive axiom dependencies of {total} Relative declarations."
