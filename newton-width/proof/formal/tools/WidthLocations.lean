import AllOrder
import Lean

open Lean Elab Command

-- Read module ownership and source ranges directly from the imported environment.
run_cmd do
  let env := (← getEnv).setExporting false
  let mut entries := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`certificates).isPrefixOf mod || (`ElevenTwenty).isPrefixOf mod then
      for name in env.header.moduleData[i]!.constNames do
        let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
        entries := entries.push (name.toString, mod.toString, line)
  logInfo m!"SOURCE_INDEX {toJson entries |>.compress}"
