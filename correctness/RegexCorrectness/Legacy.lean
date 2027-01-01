module

public import RegexCorrectness.NFA
public import RegexCorrectness.Backtracker
public import RegexCorrectness.VM

/-! The original Path-based NFA and engine proofs. Ordered search correctness does not import
this module. Import it explicitly to use the legacy Path and capture-history theorems. -/
