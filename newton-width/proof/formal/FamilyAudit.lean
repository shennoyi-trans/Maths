import Lean
import certificates.AllOrderSAT

example : ElevenTwenty.OriginalChildStatement.Statement := @ElevenTwenty.AllOrderSAT.lower_bound

open Lean Elab Command

private def localModule (n : Name) := (`certificates).isPrefixOf n || (`ElevenTwenty).isPrefixOf n

elab "#auditLocal " root:ident : command => do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut total : Nat := 0
  for i in [:env.header.moduleNames.size] do
    if localModule env.header.moduleNames[i]! then
      for name in env.header.moduleData[i]!.constNames do
        let axioms ← liftCoreM (collectAxioms name)
        unless axioms.all (fun a => allowed.contains a) do
          throwError "unexpected axiom on {name}: {axioms}"
        total := total+1
  let mut todo := #[root.getId]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    unless seen.contains name do
      let some idx := env.getModuleIdxFor? name | throwError "unknown owner of {name}"
      if localModule env.header.moduleNames[idx]! then
        let some ci := env.checked.get.find? name | throwError "unavailable declaration {name}"
        let used := ci.getUsedConstantsAsSet
        if used.contains ``sorryAx then throwError "unavailable proof body in {name}"
        todo := todo ++ used.toList.toArray
        seen := seen.insert name
  unless seen.contains `ElevenTwenty.BalancedCycleTail.bound &&
    seen.contains `ElevenTwenty.PhysicalChildArray.slice &&
    seen.contains `ElevenTwenty.RootCallRegime.schedule do
    throwError "the theorem does not transitively use the layout bound, packet slice and schedule"
  let deps := (seen.toList.map Name.toString).mergeSort (· ≤ ·)
  logInfo m!"CHECKED_DECLARATIONS {total}"
  logInfo m!"THEOREM_CLOSURE {toJson deps |>.compress}"

#auditLocal ElevenTwenty.AllOrderSAT.lower_bound
#print axioms ElevenTwenty.AllOrderSAT.lower_bound
