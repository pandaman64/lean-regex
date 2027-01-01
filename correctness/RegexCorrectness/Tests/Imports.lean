import Lean
import RegexCorrectness

-- Keep the default library import independent of the optional legacy proofs.
open Lean Elab Command in
run_cmd
  let env := (← getEnv).setExporting false
  if env.contains `Regex.NFA.Path then
    throwError "RegexCorrectness imports the legacy NFA.Path semantics"
