module

@[expose]
public section

namespace Regex.NFA.Semantics.Backtracking

/-- Ordered, finite backtracking tree for a fixed input. Read and anchor nodes are
contracted; effects on the successful path are kept in the leaf payload. -/
inductive Tree (α : Type) where
  | fail
  | done (a : α)
  | fork (first second : Tree α)

namespace Tree

variable {α β : Type}

/-- Give each successful prefix its continuation, before considering its sibling. -/
def bind (t : Tree α) (k : α → Tree β) : Tree β :=
  match t with
  | .fail => .fail
  | .done a => k a
  | .fork l r => .fork (l.bind k) (r.bind k)

def leaves : Tree α → List α
  | .fail => []
  | .done a => [a]
  | .fork l r => l.leaves ++ r.leaves

def first : Tree α → Option α
  | .fail => none
  | .done a => some a
  | .fork l r => l.first <|> r.first

end Tree

end Regex.NFA.Semantics.Backtracking

end
