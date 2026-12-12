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
  -- Traverse proof bodies inside the project. An inventory row alone
  -- cannot tell whether an application was replaced by an assumption.
  let mut todo := [``Relative.article_main]
  let mut seen : NameSet := {}
  while let n :: more := todo do
    todo := more
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | continue
    let some body := ci.value? (allowOpaque := true) | continue
    for dep in body.getUsedConstants do
      if (`Relative).isPrefixOf dep || (`_private.Relative).isPrefixOf dep then
        todo := dep :: todo
  let steps := [``Relative.finite_case, ``Relative.selected_powers, ``Relative.Drops.stopping,
    ``Relative.Drops.on_hit, ``Relative.Drops.separation, ``Relative.Drops.majorant,
    ``Relative.CircleTests.half_of_period, ``Relative.rotation_roots,
    ``Relative.half_defect, ``Relative.coarse_localization, ``Relative.FiniteTrace.comparison,
    ``Relative.proper_case, ``Relative.finite_position, ``Relative.cartan_selection,
    ``Relative.discrete_position, ``Relative.core_restriction, ``Relative.remove_modes,
    ``Relative.disjoint_cuts, ``Relative.sign_conjugations, ``Relative.central_vanishing,
    ``Relative.site_change, ``Relative.simultaneous_sites, ``Relative.spatial_extension,
    ``Relative.amplify_selected, ``Relative.reduce_to_flips, ``Relative.split_step,
    ``Relative.lift_conjugations, ``Relative.polynomial_transfer]
  let missing := steps.filter fun n => !(seen.contains n)
  unless missing.isEmpty do
    throwError "Missing proof dependencies of article_main: {missing}"
  logInfo m!"Found {steps.length} required intermediate results in the proof of article_main."
  -- Match the exact names in the register against the compiled environment.
  let source ← IO.FS.readFile "PROOF_STATUS.md"
  let mut entries : Nat := 0
  let mut refs : Nat := 0
  for line in source.splitOn "\n" do
    if line.startsWith "| `" then
      entries := entries + 1
      let some cell := (line.splitOn "|")[4]? | throwError "Bad inventory row"
      let mut inName := false
      let mut proof := false
      for part in cell.splitOn "`" do
        if inName then
          let n := (`Relative).append part.toName
          let some info := env.find? n | throwError "Missing compiled declaration {n}"
          if let .thmInfo _ := info then proof := true
          refs := refs + 1
        inName := !inName
      if !proof && !(line.contains "| Unverified |") then
        throwError "No theorem in inventory row {entries}"
  unless entries == 15 do throwError "Incomplete statement inventory"
  logInfo m!"Resolved {refs} registered names across {entries} entries in the compiled environment."
