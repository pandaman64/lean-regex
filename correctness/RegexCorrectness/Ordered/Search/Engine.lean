module

public import RegexCorrectness.Ordered.Search.Buffer
public import RegexCorrectness.Ordered.Compiler.Search
public import RegexCorrectness.Ordered.Search.ExprBuffer

open String (Pos)
open Regex.Data (Expr)

public section

namespace Regex

/-- The engines return the same buffer for any well-formed NFA. -/
theorem backtracker_eq_vm {s : String} (nfa : NFA) (wf : nfa.WellFormed) (n : Nat) (p : Pos s) :
    Backtracker.captureNextBuf nfa wf n p = VM.captureNextBuf nfa wf n p := by
  rw [Backtracker.captureNextBuf_eq_firstAtOrAfter, VM.captureNextBuf_eq_firstAtOrAfter]

/-- The bounded backtracker returns the first ordered Expr match as a buffer. -/
theorem Backtracker.captureNextBuf_eq_ordered {s : String} (e : Expr) (n : Nat) (p : Pos s) :
    captureNextBuf (NFA.compile e) NFA.compile_wf n p = Expr.Ordered.searchBuffer e n p := by
  rw [captureNextBuf_eq_firstAtOrAfter, ← Expr.Ordered.firstAtOrAfter_compile_eq, Option.map_map]
  rfl

/-- The PikeVM returns the first ordered Expr match as a buffer. -/
theorem VM.captureNextBuf_eq_ordered {s : String} (e : Expr) (n : Nat) (p : Pos s) :
    captureNextBuf (NFA.compile e) NFA.compile_wf n p = Expr.Ordered.searchBuffer e n p := by
  rw [captureNextBuf_eq_firstAtOrAfter, ← Expr.Ordered.firstAtOrAfter_compile_eq, Option.map_map]
  rfl

end Regex

end
