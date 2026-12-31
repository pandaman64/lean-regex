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

/-- Keep both branches, putting `l` first exactly when `leftFirst` is true. -/
def choice (leftFirst : Bool) (l r : Tree α) : Tree α :=
  if leftFirst then .fork l r else .fork r l

theorem bind_choice (g : Bool) (l r : Tree α) (k : α → Tree β) :
    (choice g l r).bind k = choice g (l.bind k) (r.bind k) := by
  cases g <;> rfl

theorem bind_assoc {γ : Type} (t : Tree α) (k : α → Tree β) (l : β → Tree γ) :
    (t.bind k).bind l = t.bind (fun x => (k x).bind l) := by
  induction t <;> simp [bind, *]

theorem leaves_bind (t : Tree α) (k : α → Tree β) :
    (t.bind k).leaves = t.leaves.flatMap (fun x => (k x).leaves) := by
  induction t <;> simp [bind, leaves, List.flatMap_append, *]

theorem mem_bind_iff {t : Tree α} {k : α → Tree β} {y : β} :
    y ∈ (t.bind k).leaves ↔ ∃ x ∈ t.leaves, y ∈ (k x).leaves := by
  rw [leaves_bind, List.mem_flatMap]

theorem mem_bind_of {t : Tree α} {k : α → Tree β} {x : α} {y : β}
    (hx : x ∈ t.leaves) (hy : y ∈ (k x).leaves) : y ∈ (t.bind k).leaves :=
  mem_bind_iff.mpr ⟨x, hx, hy⟩

theorem mem_choice_iff {g : Bool} {l r : Tree α} {x : α} :
    x ∈ (choice g l r).leaves ↔ x ∈ l.leaves ∨ x ∈ r.leaves := by
  cases g <;> simp [choice, leaves, or_comm]

theorem leaves_bind_done (t : Tree α) (f : α → β) :
    (t.bind fun x => .done (f x)).leaves = t.leaves.map f := by
  induction t <;> simp [bind, leaves, *]

theorem first_bind_done (t : Tree α) (f : α → β) :
    (t.bind fun x => .done (f x)).first = t.first.map f := by
  induction t with
  | fail | done => rfl
  | fork l r il ir =>
    simp only [bind, first, il, ir]
    cases l.first <;> rfl

theorem mem_leaves_of_first {t : Tree α} {x : α}
    (h : t.first = some x) : x ∈ t.leaves := by
  induction t with
  | fail => cases h
  | done a => simpa [Tree.first, Tree.leaves] using h.symm
  | fork l r ihl ihr =>
    simp only [Tree.first] at h
    simp only [Tree.leaves, List.mem_append]
    cases hl : l.first with
    | none => exact Or.inr (ihr (by simpa [hl] using h))
    | some a => exact Or.inl (ihl (by simpa [hl] using h))

end Tree

end Regex.NFA.Semantics.Backtracking

end
