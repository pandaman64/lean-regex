module

public import RegexCorrectnessVibe.ExprTree.Captures
public import RegexCorrectnessVibe.ExprTree.Correctness
import all RegexCorrectnessVibe.ExprTree.Basic
import all RegexCorrectnessVibe.ExprTree.Correctness
import all RegexCorrectnessVibe.ExprTree.Simulation
import all RegexCorrectnessVibe.ExprTree.Reachability

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Edge Reaches)

public section

namespace Regex.Data.Expr.Ordered

/-- One successful step of `expand`, ignoring capture writes and priority. -/
private inductive Move {s : String} : Step → Pos s → Continuation → Pos s → Prop where
  | epsilon {k p} : Move (.epsilon k) p k p
  | anchor {a p k} : a.test p → Move (.anchor a k) p k p
  | char {p c k} (h : p ≠ s.endPos) : p.get h = c → Move (.char c k) p k (p.next h)
  | classes {p cs k} (h : p ≠ s.endPos) : p.get h ∈ cs → Move (.classes cs k) p k (p.next h)
  | save {slot k p} : Move (.save slot k) p k p
  | left {l r p} : Move (.choice l r) p l p
  | right {l r p} : Move (.choice l r) p r p

private inductive Exec {s : String} (q : Pos s) : Continuation → Pos s → Prop where
  | done {key action k} : expand key action k = .accept → Exec q ((key, action) :: k) q
  | step {key action k p next u} : Move (expand key action k) p next u → Exec q next u → Exec q ((key, action) :: k) p

private theorem choose {s : String} {p : Pos s} {l r : Continuation} (g : Bool) :
    Move (orderedChoice g l r) p l p ∧ Move (orderedChoice g l r) p r p := by
  cases g
  · exact ⟨.right, .left⟩
  · exact ⟨.left, .right⟩

private theorem loop_back {s : String} {p q : Pos s} {g : Bool} {body : Expr}
    {key : Key} {k : Continuation} (tail : Exec q k p) :
    Exec q ((key, .loopBackedge g body) :: k) p :=
  .step (choose g).2 tail

private theorem captures_exec {s : String} {p m : Pos s} {e : Expr} {groups : CaptureGroups s}
    (cap : e.Captures p m groups) {q : Pos s} (k : Continuation) (addr : Address)
    (tail : Exec q k m) : Exec q (enter addr e k) p := by
  induction cap generalizing k addr with
  | char hp hc => exact .step (.char hp hc) tail
  | sparse hp hc => exact .step (.classes hp hc) tail
  | epsilon => exact .step .epsilon tail
  | anchor pass => exact .step (.anchor pass) tail
  | group c ih => exact .step .save (ih _ _ (.step .save tail))
  | alternateLeft c ih => exact .step .left (ih _ _ tail)
  | alternateRight c ih => exact .step .right (ih _ _ tail)
  | concat c d ihc ihd => exact ihc _ _ (ihd _ _ tail)
  | @loopEpsilon p g body =>
    by_cases hc : body.mustConsume = true
    · exact .step (by simp [expand, hc]; exact .epsilon) (loop_back tail)
    · exact .step (by simp [expand, hc]; exact (choose g).2) tail
  | @loopConcat p m r a b required g body c d ihc ihd =>
    let back := (⟨addr, .backedge⟩, Action.loopBackedge g body) :: k
    -- The induction hypothesis for the optional suffix starts at a fresh
    -- loop entry, whereas the real execution resumes at the backedge.
    have suffix : Exec q back m := by
      have h := ihd k addr tail
      change Exec q ((⟨addr, .entry⟩, .loopEntry false g body) :: k) m at h
      cases h with
      | done h =>
        by_cases hc : body.mustConsume = true <;> cases g <;> simp [expand, hc, orderedChoice] at h
      | step move resume =>
        by_cases hc : body.mustConsume = true
        · simp only [expand, Bool.false_eq_true, ite_false, hc, ite_true] at move
          cases move
          exact resume
        · simp only [expand, Bool.false_eq_true, ite_false, hc] at move
          exact .step move resume
    have runBody := ihc back (false :: addr) suffix
    by_cases hreq : required = true
    · exact .step (by simp [expand, hreq]; exact .epsilon) runBody
    · by_cases hc : body.mustConsume = true
      · exact .step (by simp [expand, hreq, hc]; exact .epsilon)
          (show Exec q back p from .step (choose g).1 runBody)
      · exact .step (by simp [expand, hreq, hc]; exact (choose g).1) runBody

private theorem Exec.reaches {s : String} {q p : Pos s} {k : Continuation}
    (h : Exec q k p) {final : NFA} {labels : Array Key} {pc : Nat} (atPC : At final labels k pc) :
    ∃ n, Reaches final.nodes q n pc p := by
  induction h generalizing pc with
  | done he =>
    obtain ⟨_, _, _, _, eq, hn, matchStep⟩ := atPC.head
    cases eq
    rw [he] at matchStep
    cases matchStep
    exact ⟨0, .done hn.1⟩
  | @step key action k p next u move resume ih =>
    obtain ⟨_, _, _, _, eq, hn, matchStep⟩ := atPC.head
    cases eq
    generalize he : expand _ _ _ = instr at move matchStep
    have prepend {dest} (edge : Edge final.nodes pc p dest u) (h : At final labels next dest) :
        ∃ n, Reaches final.nodes q n pc p := by
      obtain ⟨n, r⟩ := ih h
      exact ⟨n + 1, .step edge r⟩
    cases matchStep <;> cases move
    · exact prepend (.epsilon hn.1) ‹At _ _ _ _›
    · exact prepend (.anchor hn.1 ‹_›) ‹At _ _ _ _›
    · exact prepend (.char ‹_› hn.1 ‹_›) ‹At _ _ _ _›
    · exact prepend (.classes ‹_› hn.1 ‹_›) ‹At _ _ _ _›
    · exact prepend (.save hn.1) ‹At _ _ _ _›
    · exact prepend (.left hn.1) ‹At _ _ _ _›
    · exact prepend (.right hn.1) ‹At _ _ _ _›

/-- The ordered tree and `Expr.Captures` reach the same endpoints. The
reverse direction forgets writes, which can change when cycles are removed. -/
theorem exists_leaf_iff_captures {s : String} {e : Expr} {p q : Pos s} :
    (∃ writes, (q, writes) ∈ (tree e p).leaves) ↔ ∃ g, e.Captures p q g := by
  constructor
  · rintro ⟨_, hit⟩
    obtain ⟨g, cap, _⟩ := captures_of_mem_leaves hit
    exact ⟨g, cap⟩
  · rintro ⟨_, cap⟩
    have exec := captures_exec cap [(⟨[], .accept⟩, .accept)] [] (.done rfl)
    obtain ⟨_, run⟩ := exec.reaches (compile_at e)
    obtain ⟨slots, hit⟩ := run.explore_has_endpoint
    change (q, slots) ∈ (NFA.Semantics.Backtracking.tree e p).leaves at hit
    rw [← leaves_compile_eq] at hit
    obtain ⟨⟨stop, writes⟩, leaf, eq⟩ := List.mem_map.mp hit
    have h : stop = q := congrArg Prod.fst eq
    exact ⟨writes, h ▸ leaf⟩

end Regex.Data.Expr.Ordered

end
