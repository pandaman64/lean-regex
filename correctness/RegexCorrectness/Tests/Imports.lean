import Lean
import RegexCorrectness
import RegexCorrectness.Backtracker
import RegexCorrectness.NFA
import RegexCorrectness.Strategy
import RegexCorrectness.VM

-- Neither the library root nor an engine umbrella should expose the removed Path semantics.
open Lean Elab Command in
run_cmd
  let env := (← getEnv).setExporting false
  if env.contains `Regex.NFA.Path then
    throwError "a correctness umbrella imports the removed NFA.Path semantics"
