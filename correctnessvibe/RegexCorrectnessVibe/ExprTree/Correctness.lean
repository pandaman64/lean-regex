module

public import RegexCorrectnessVibe.ExprTree.Compile
public import RegexCorrectnessVibe.Backtracking.Search
import all RegexCorrectnessVibe.ExprTree.Basic
import all RegexCorrectnessVibe.ExprTree.Compile
import all RegexCorrectnessVibe.ExprTree.Simulation

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree Slots historySlots budget explore firstAt)

public section

namespace Regex.Data.Expr.Ordered

/-- A labeled fragment occurs at this base in the final code, after any
loop placeholders have been patched. -/
private def Embeds (code : Fragment) (base : Nat) (part : Fragment) : Prop :=
  ∀ i, i < part.size → code[base + i]? = part[i]?

private theorem Embeds.left {code l r : Fragment} {base : Nat}
    (h : Embeds code base (l ++ r)) : Embeds code base l := by
  intro i hi
  rw [h i (by simp; omega), Array.getElem?_append_left hi]

private theorem Embeds.right {code l r : Fragment} {base : Nat}
    (h : Embeds code base (l ++ r)) : Embeds code (base + l.size) r := by
  intro i hi
  rw [Nat.add_assoc, h (l.size + i) (by simp; omega), Array.getElem?_append_right (by omega)]
  simp

private theorem Embeds.first {code : Fragment} {base : Nat} {key : Key} {node : NFA.Node}
    (h : Embeds code base #[(key, node)]) : code[base]? = some (key, node) := by
  simpa using h 0 (by simp)

private theorem Embeds.last {code pre : Fragment} {base : Nat} {key : Key} {node : NFA.Node}
    (h : Embeds code base (pre ++ #[(key, node)])) :
    code[start base (pre ++ #[(key, node)])]? = some (key, node) := by
  have eq : start base (pre ++ #[(key, node)]) = base + pre.size := by
    simp [start, ← Nat.add_assoc]
  rw [eq]
  exact h.right.first

private def loopBranch (greedy : Bool) (bodyStart next : Nat) : NFA.Node :=
  if greedy then .split bodyStart next else .split next bodyStart

/-- Relate a continuation to its compiled control. A loop backedge stores the
body fragment and the exit continuation, not a recursive premise for itself. -/
private inductive ContAt (code : Fragment) : Continuation → Nat → Prop where
  | accept (h : code[0]? = some (⟨[], .accept⟩, .done)) : ContAt code [(⟨[], .accept⟩, .accept)] 0
  | expr {base next addr e k} : Embeds code base (layout base next addr e) → ContAt code k next →
    ContAt code (enter addr e k) (start base (layout base next addr e))
  | close {pc next addr tag k} : code[pc]? = some (⟨addr, .close⟩, .save (2 * tag + 1) next) →
    ContAt code k next → ContAt code ((⟨addr, .close⟩, .closeGroup tag) :: k) pc
  | back {pc next addr greedy e k} :
    code[pc]? = some (⟨addr, .backedge⟩,
      loopBranch greedy (start (pc + 1) (layout (pc + 1) pc (false :: addr) e)) next) →
    Embeds code (pc + 1) (layout (pc + 1) pc (false :: addr) e) → ContAt code k next →
    ContAt code ((⟨addr, .backedge⟩, .loopBackedge greedy e) :: k) pc

private def MatchedHead (code : Fragment) (k : Continuation) (pc : Nat) : Prop :=
  ∃ key action rest node, k = (key, action) :: rest ∧ code[pc]? = some (key, node) ∧
    StepMatches (ContAt code) (expand key action rest) node

private theorem matched_choice {code : Fragment} {greedy : Bool} {l r : Continuation} {i j : Nat}
    (hl : ContAt code l i) (hr : ContAt code r j) :
    StepMatches (ContAt code) (orderedChoice greedy l r) (loopBranch greedy i j) := by
  cases greedy
  · exact .choice hr hl
  · exact .choice hl hr

private theorem matched_entry {code pre : Fragment} {base : Nat} {addr : Address} {node : NFA.Node}
    {action : Action} {rest : Continuation} (h : Embeds code base (pre ++ entry addr node))
    (step : StepMatches (ContAt code) (expand ⟨addr, .entry⟩ action rest) node) :
    MatchedHead code ((⟨addr, .entry⟩, action) :: rest) (start base (pre ++ entry addr node)) :=
  ⟨_, _, _, _, rfl, h.last, step⟩

private theorem matched_atom {code : Fragment} {base : Nat} {addr : Address} {node : NFA.Node}
    {action : Action} {rest : Continuation} (h : Embeds code base (entry addr node))
    (step : StepMatches (ContAt code) (expand ⟨addr, .entry⟩ action rest) node) :
    MatchedHead code ((⟨addr, .entry⟩, action) :: rest) (start base (entry addr node)) :=
  ⟨_, _, _, _, rfl, by simpa [start, entry] using h.first, step⟩

private theorem enter_matches {code : Fragment} {base next : Nat} {addr : Address} {e : Expr}
    {k : Continuation} (h : Embeds code base (layout base next addr e)) (hk : ContAt code k next) :
    MatchedHead code (enter addr e k) (start base (layout base next addr e)) := by
  induction e generalizing base next addr k with
  | empty => exact matched_atom h .reject
  | epsilon => exact matched_atom h (.epsilon hk)
  | anchor => exact matched_atom h (.anchor hk)
  | char => exact matched_atom h (.char hk)
  | classes => exact matched_atom h (.classes hk)
  | concat l r ihl ihr =>
    simp only [layout] at h ⊢
    simpa [enter, start, Array.size_append, Nat.add_assoc] using
      ihl h.right (ContAt.expr h.left hk)
  | group tag e ih =>
    simp only [layout, enter]
    simp only [layout] at h
    exact matched_entry h (.save (.expr h.left.right (.close h.left.left.first hk)))
  | alternate l r ihl ihr =>
    simp only [layout, enter]
    simp only [layout] at h
    exact matched_entry h (.choice (.expr h.left.left hk) (.expr h.left.right hk))
  | loop required greedy e ih =>
    simp only [layout, enter]
    simp only [layout] at h
    have back := ContAt.back h.left.left.first h.left.right hk
    have again := ContAt.expr h.left.right back
    apply matched_entry h
    simp only [expand]
    split
    · exact .epsilon again
    next required =>
      split
      · exact .epsilon back
      · exact matched_choice again hk

private theorem ContAt.matches {code : Fragment} {k : Continuation} {pc : Nat}
    (h : ContAt code k pc) : MatchedHead code k pc := by
  cases h with
  | accept h => exact ⟨_, _, _, _, rfl, h, .accept⟩
  | expr h hk => exact enter_matches h hk
  | close h hk => exact ⟨_, _, _, _, rfl, h, .save hk⟩
  | back h body hk => exact ⟨_, _, _, _, rfl, h, matched_choice (.expr body (.back h body hk)) hk⟩

private theorem layout_simulation (code : Fragment) (nd : (code.map Prod.fst).toList.Nodup) :
    Simulation (ContAt code) (code.map Prod.fst) (code.map Prod.snd) where
  unique := nd
  step h := by
    obtain ⟨key, action, rest, node, eq, hn, matchStep⟩ := h.matches
    exact ⟨key, action, rest, node, eq, by simp [hn], by simp [hn], matchStep⟩

private theorem initial_continuation (e : Expr) :
    ContAt (compiledLayout e) (enter [] e [(⟨[], .accept⟩, .accept)]) (NFA.compile e).start := by
  have whole : Embeds (compiledLayout e) 0 (compiledLayout e) := by
    intro i _
    simp
  have eq : (NFA.compile e).start = start 1 (layout 1 0 [] e) := by
    rw [NFA.start, NFA.size, ← compiledLayout_nodes]
    simp [compiledLayout, start]
  rw [eq]
  exact .expr whole.right (.accept whole.left.first)

private theorem initial_available (e : Expr) :
    Available ((compiledLayout e).map Prod.fst) (⟨[], .accept⟩ :: keys [] e) [] := by
  intro i key hi
  rw [← Array.getElem?_toList] at hi
  exact iff_of_true ((compiledLayout_keys e).mem_iff.mp (List.mem_of_getElem? hi)) (by simp)

/-- After replaying the Expr capture writes, the entire anchored tree equals
the ordered exploration of the compiled NFA. In particular, failing branches
and duplicate successes are preserved, not just the preferred result. -/
theorem tree_compile_eq {s : String} (e : Expr) (p : Pos s) :
    (tree e p).bind (fun (q, writes) => .done (q, historySlots writes)) =
      NFA.Semantics.Backtracking.tree e p := by
  let code := compiledLayout e
  have sim : Simulation (ContAt code) (code.map Prod.fst) (NFA.compile e).nodes := by
    rw [← compiledLayout_nodes]
    exact layout_simulation code (compiledLayout_keys_nodup e)
  have allNd := (compiledLayout_keys e).nodup_iff.mp (compiledLayout_keys_nodup e)
  have avail := initial_available e
  exact run_eq_explore sim allNd avail (initial_continuation e) avail allNd
    (by simp) (by simp) (Nat.le_refl _)

private theorem project_first {s : String} (t : Tree (Result s)) :
    (project t).first = t.first.map (fun (q, writes) => (q, historySlots writes)) := by
  induction t with
  | fail | done => rfl
  | fork l r ihl ihr =>
    change ((project l).first <|> (project r).first) =
      (l.first <|> r.first).map _
    rw [ihl, ihr]
    cases l.first <;> rfl

private theorem project_leaves {s : String} (t : Tree (Result s)) :
    (project t).leaves = t.leaves.map (fun (q, writes) => (q, historySlots writes)) := by
  induction t with
  | fail | done => rfl
  | fork l r ihl ihr =>
    change (project l).leaves ++ (project r).leaves = (l.leaves ++ r.leaves).map _
    rw [ihl, ihr, List.map_append]

theorem first_compile_eq {s : String} (e : Expr) (p : Pos s) :
    (tree e p).first.map (fun (q, writes) => (q, historySlots writes)) =
      firstAt (NFA.compile e).nodes (NFA.compile e).start p := by
  rw [← project_first]
  exact congrArg Tree.first (tree_compile_eq e p)

theorem leaves_compile_eq {s : String} (e : Expr) (p : Pos s) :
    (tree e p).leaves.map (fun (q, writes) => (q, historySlots writes)) =
      (NFA.Semantics.Backtracking.tree e p).leaves := by
  rw [← project_leaves]
  exact congrArg Tree.leaves (tree_compile_eq e p)

end Regex.Data.Expr.Ordered

end
