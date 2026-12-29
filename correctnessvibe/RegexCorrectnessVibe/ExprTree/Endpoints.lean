module

public import RegexCorrectnessVibe.ExprTree.Captures
public import RegexCorrectnessVibe.ExprTree.Correctness
import all RegexCorrectnessVibe.ExprTree.Reachability

set_option autoImplicit false

public section

namespace Regex.Data.Expr.Ordered

private inductive Move {s : String} : Step → s.Pos → Cursor → s.Pos → Prop where
  | epsilon {k p} : Move (.epsilon k) p k p
  | anchor {a p k} : a.test p → Move (.anchor a k) p k p
  | char {p c k} (h : p ≠ s.endPos) : p.get h = c → Move (.char c k) p k (p.next h)
  | classes {p cs k} (h : p ≠ s.endPos) : p.get h ∈ cs → Move (.classes cs k) p k (p.next h)
  | save {slot k p} : Move (.save slot k) p k p
  | left {l r p} : Move (.fork l r) p l p
  | right {l r p} : Move (.fork l r) p r p

/-- A finite successful cursor execution without the revisit guard or capture writes. -/
private inductive Exec {s : String} (q : s.Pos) : Cursor → s.Pos → Prop where
  | done {cur} : step cur = .accept → Exec q cur q
  | step {cur p next u} : Move (step cur) p next u → Exec q next u → Exec q cur p

private theorem endpoint_choose {s : String} {p : s.Pos} {l r : Cursor} (g : Bool) :
    Move (ordered g l r) p l p ∧ Move (ordered g l r) p r p := by
  cases g
  · exact ⟨.right, .left⟩
  · exact ⟨.left, .right⟩

/-- An optional loop suffix may run at the backedge of either kind of loop.
The static loop expression is unchanged, including its original required bit. -/
private inductive CaptureStart : Expr → Type where
  | entry {e : Expr} : CaptureStart e
  | back (required : Bool) {greedy : Bool} {body : Expr} : CaptureStart (.loop false greedy body)

private def CaptureStart.cursor {e : Expr} (start : CaptureStart e) (ctx : Context) : Cursor :=
  match start with
  | .entry => enter e ctx
  | @CaptureStart.back required greedy body => .back required greedy body ctx

private def CaptureStart.exit {e : Expr} (start : CaptureStart e) (ctx : Context) : Cursor :=
  match start with
  | .entry => resume e ctx
  | @CaptureStart.back required greedy body => resume (.loop required greedy body) ctx

private theorem captures_exec {s : String} {p m : s.Pos} {e : Expr} {groups : CaptureGroups s}
    (cap : e.Captures p m groups) {q : s.Pos} (ctx : Context) (start : CaptureStart e)
    (tail : Exec q (start.exit ctx) m) : Exec q (start.cursor ctx) p := by
  induction cap generalizing ctx with
  | char hp hc => cases start; exact .step (.char hp hc) tail
  | sparse hp hc => cases start; exact .step (.classes hp hc) tail
  | epsilon => cases start; exact .step .epsilon tail
  | anchor pass => cases start; exact .step (.anchor pass) tail
  | group _ ih => cases start; exact .step .save (ih _ .entry (.step .save tail))
  | alternateLeft _ ih => cases start; exact .step .left (ih _ .entry tail)
  | alternateRight _ ih => cases start; exact .step .right (ih _ .entry tail)
  | concat _ _ ihc ihd => cases start; exact ihc _ .entry (ihd _ .entry tail)
  | @loopEpsilon p g body =>
    cases start with
    | entry =>
      by_cases hc : body.mustConsume = true
      · exact .step (by simp [CaptureStart.cursor, enter, step, hc]; exact .epsilon)
          (.step (cur := .back false g body ctx) (endpoint_choose g).2 tail)
      · exact .step (by simp [CaptureStart.cursor, enter, step, hc]; exact (endpoint_choose g).2) tail
    | back => exact .step (endpoint_choose g).2 tail
  | @loopConcat p m r a b required g body c d ihc ihd =>
    have runBody (req : Bool) (tail : Exec q (resume (.loop req g body) ctx) r) :
        Exec q (enter body (.loopBody req g :: ctx)) p :=
      ihc _ .entry (ihd ctx (.back req) tail)
    cases start with
    | entry =>
      by_cases hreq : required = true
      · exact .step (by simp [CaptureStart.cursor, enter, step, hreq]; exact .epsilon)
          (runBody required tail)
      · by_cases hc : body.mustConsume = true
        · exact .step (by simp [CaptureStart.cursor, enter, step, hreq, hc]; exact .epsilon)
            (show Exec q (.back required g body ctx) p from
              .step (endpoint_choose g).1 (runBody required tail))
        · exact .step (by simp [CaptureStart.cursor, enter, step, hreq, hc]; exact (endpoint_choose g).1)
            (runBody required tail)
    | back req => exact .step (endpoint_choose g).1 (runBody req tail)

open Regex.NFA.Semantics.Backtracking (Edge Reaches)

private theorem Exec.reaches {s : String} {q p : s.Pos} {cur : Cursor} (h : Exec q cur p)
    (e : Expr) {pc : Nat} (atPC : (controlTable e)[pc]? = some cur) :
    ∃ n, Reaches (NFA.compile e).nodes q n pc p := by
  induction h generalizing pc with
  | done he =>
    obtain ⟨_, hn, hs⟩ := step_at atPC
    rw [he] at hs
    cases hs
    exact ⟨0, .done hn⟩
  | @step cur p k u hm _ ih =>
    obtain ⟨_, hn, hs⟩ := step_at atPC
    have prepend {dest} (ht : (controlTable e)[dest]? = some k)
        (edge : Edge (NFA.compile e).nodes pc p dest u) :
        ∃ n, Reaches (NFA.compile e).nodes q n pc p := by
      obtain ⟨n, reach⟩ := ih ht
      exact ⟨n + 1, .step edge reach⟩
    generalize he : Ordered.step cur = instr at hm hs
    cases hs <;> cases hm
    · exact prepend ‹_› (.epsilon hn)
    · exact prepend ‹_› (.anchor hn ‹_›)
    · exact prepend ‹_› (.char _ hn ‹_›)
    · exact prepend ‹_› (.classes _ hn ‹_›)
    · exact prepend ‹_› (.save hn)
    · exact prepend ‹_› (.left hn)
    · exact prepend ‹_› (.right hn)

/-- Every capture derivation has a successful zipper leaf at the same endpoint.
The leaf's writes need not equal those of that derivation. -/
theorem exists_leaf_of_captures {s : String} {e : Expr} {p q : s.Pos} {g : CaptureGroups s}
    (cap : e.Captures p q g) : ∃ writes, (q, writes) ∈ (tree e p).leaves := by
  have exec := captures_exec cap [] .entry (.done (cur := .accept) rfl)
  obtain ⟨_, reach⟩ := exec.reaches e (entry_correspondence e)
  obtain ⟨slots, hit⟩ := reach.explore_has_endpoint
  change (q, slots) ∈ (NFA.Semantics.Backtracking.tree e p).leaves at hit
  rw [← leaves_compile_eq] at hit
  obtain ⟨⟨stop, writes⟩, leaf, eq⟩ := List.mem_map.mp hit
  have h : stop = q := congrArg Prod.fst eq
  exact ⟨writes, h ▸ leaf⟩

/-- Revisit checks preserve reachable endpoints, not necessarily their writes. -/
theorem exists_leaf_iff_captures {s : String} {e : Expr} {p q : s.Pos} :
    (∃ writes, (q, writes) ∈ (tree e p).leaves) ↔ ∃ g, e.Captures p q g := by
  constructor
  · rintro ⟨_, hit⟩
    obtain ⟨g, cap, _⟩ := captures_of_mem_leaves hit
    exact ⟨g, cap⟩
  · rintro ⟨_, cap⟩
    exact exists_leaf_of_captures cap

end Regex.Data.Expr.Ordered

end