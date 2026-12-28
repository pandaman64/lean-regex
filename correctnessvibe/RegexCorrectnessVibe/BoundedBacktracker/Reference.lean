module

public import RegexCorrectnessVibe.Backtracking.Search
public import RegexCorrectnessVibe.BoundedBacktracker.Priority
import all RegexCorrectnessVibe.BoundedBacktracker.Priority

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Slots Tree budget explore firstAt remaining bytes_next_lt)

@[expose]
public section

namespace Regex.Backtracker.Reference

abbrev Key (s : String) := Nat × Pos s
abbrev Config (s : String) := Key s × Slots s

/-- An edge records its new key and an optional capture write at the source position. -/
def nodeEdges {s : String} (p : Pos s) : NFA.Node → List (Key s × Option Nat)
  | .done | .fail => []
  | .epsilon next => [((next, p), none)]
  | .split l r => [((l, p), none), ((r, p), none)]
  | .save i next => [((next, p), some i)]
  | .anchor a next => if a.test p then [((next, p), none)] else []
  | .char c next => if h : p ≠ s.endPos then
      if p.get h = c then [((next, p.next h), none)] else [] else []
  | .sparse cs next => if h : p ≠ s.endPos then
      if p.get h ∈ cs then [((next, p.next h), none)] else [] else []

def edges {s : String} (code : Array NFA.Node) (k : Key s) : List (Key s × Option Nat) :=
  (code[k.1]?).elim [] (nodeEdges k.2)

def accept {s : String} (code : Array NFA.Node) (k : Key s) : Bool :=
  (code[k.1]?).any NFA.Node.isDone

def children {s : String} (code : Array NFA.Node) (t : Config s) : List (Config s) :=
  (edges code t.1).map fun (k, write) =>
    (k, write.elim t.2 fun i j => if j = i then some t.1.2 else t.2 j)

def result {s : String} (t : Config s) : Pos s × Slots s := (t.1.2, t.2)

theorem children_keys {s : String} (code : Array NFA.Node) (t : Config s) :
    (children code t).map Prod.fst = (edges code t.1).map Prod.fst := by
  simp [children, List.map_map, Function.comp_def]

theorem children_respectsKey {s : String} (code : Array NFA.Node) (t t' : Config s)
    (he : t.1 = t'.1) (u : Config s) (hu : u ∈ children code t) :
    ∃ u' ∈ children code t', u.1 = u'.1 := by
  have hm : u.1 ∈ (children code t).map Prod.fst := List.mem_map.mpr ⟨u, hu, rfl⟩
  rw [children_keys, he, ← children_keys] at hm
  obtain ⟨u', hu', e⟩ := List.mem_map.mp hm
  exact ⟨u', hu', e.symm⟩

theorem respectsKey {s : String} (code : Array NFA.Node) :
    Priority.RespectsKey (K := Key s) Prod.fst (children code) := by
  exact children_respectsKey code

private theorem nodeEdges_spec {s : String} {p : Pos s} {node : NFA.Node}
    {e : Key s × Option Nat} {size : Nat} (he : e ∈ nodeEdges p node) :
    p ≤ e.1.2 ∧ (node.inBounds size → e.1.1 < size) := by
  cases node <;> simp only [nodeEdges] at he
  all_goals repeat' split at he
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  all_goals first
  | rcases he with h | h <;> subst e
  | subst e
  all_goals
    constructor
    · first | exact Pos.le_refl _ | exact Pos.le_next (h := by assumption)
    · simp only [NFA.Node.inBounds]
      omega

theorem children_spec {s : String} {nfa : NFA} (wf : nfa.WellFormed)
    {t u : Config s} (hu : u ∈ children nfa.nodes t) : u.1.1 < nfa.size ∧ t.1.2 ≤ u.1.2 := by
  rw [children] at hu
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
  cases hn : nfa.nodes[t.1.1]? with
  | none => simp [edges, hn] at he
  | some node =>
    have hh := Array.getElem?_eq_some_iff.mp hn
    have hb : node.inBounds nfa.size := wf.inBounds' _ hh.choose hh.choose_spec
    have ⟨mono, inBounds⟩ := nodeEdges_spec (p := t.1.2) (node := node) (e := e)
      (size := nfa.size) (by simpa [edges, hn] using he)
    exact ⟨inBounds hb, mono⟩

/-- Keep only the ancestor controls at the current input position. -/
def seenAt {s : String} (p : Pos s) (seen : List (Key s)) : List Nat :=
  seen.filterMap fun k => if k.2 = p then some k.1 else none

@[simp] theorem seenAt_cons {s : String} (p : Pos s) (pc : Nat) (seen : List (Key s)) :
    seenAt p ((pc, p) :: seen) = pc :: seenAt p seen := by
  simp [seenAt]

@[simp] theorem mem_seenAt {s : String} {seen : List (Key s)} {p : Pos s} {pc : Nat} :
    pc ∈ seenAt p seen ↔ (pc, p) ∈ seen := by
  simp only [seenAt, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, q⟩, hm, he⟩
    by_cases e : q = p
    · simp [e] at he
      simpa [e, he] using hm
    · simp [e] at he
  · intro hm
    exact ⟨(pc, p), hm, by simp⟩

private theorem seenAt_eq_nil_of_lt {s : String} {p : Pos s} {seen : List (Key s)}
    (h : ∀ k ∈ seen, k.2 < p) : seenAt p seen = [] := by
  induction seen with
  | nil => rfl
  | cons k ks ih =>
    have ne := (Nat.ne_of_lt (h k (by simp)))
    have neq : k.2 ≠ p := fun e => ne (congrArg (fun q : Pos s => q.offset.byteIdx) e)
    change List.filterMap _ (k :: ks) = []
    simp only [List.filterMap_cons, neq, ite_false]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

abbrev Local {s : String} (code : Array NFA.Node) :=
  Priority.Local (K := Key s) Prod.fst (accept code) (children code)

private theorem appendLocal {s : String} {code : Array NFA.Node} {active : List (Key s)}
    {xs ys : List (Config s)} {a b : Option (Config s)}
    (x : Local code active xs a) (y : Local code active ys b) :
    Local code active (xs ++ ys) (a <|> b) := by
  induction x with
  | empty => exact y
  | skip hit _ ih => exact .skip hit (ih y)
  | found fresh yes => exact .found fresh yes
  | descend fresh no head _ => exact .descend fresh no head
  | resume fresh no head _ _ ih => exact .resume fresh no head (ih y)

private theorem stepLocal {s : String} {code : Array NFA.Node} {active : List (Key s)}
    {t : Config s} {out : Option (Config s)} (fresh : t.1 ∉ active)
    (no : accept code t.1 = false) (next : Local code (t.1 :: active) (children code t) out) :
    Local code active [t] out := by
  cases out with
  | none => exact .resume fresh no next .empty
  | some _ => exact .descend fresh no next

/-- The pair-key DFS returns a configuration whose endpoint and slots are those of
`explore`. Old positions remain in the pair history but cannot block a later key. -/
theorem local_explore {s : String} (code : Array NFA.Node) (fuel pc : Nat) (p : Pos s)
    (seen : List (Key s)) (slots : Slots s) (enough : budget code.size p (seenAt p seen) ≤ fuel)
    (past : ∀ k ∈ seen, k.2 ≤ p) (nodup : (seenAt p seen).Nodup)
    (bounds : ∀ j ∈ seenAt p seen, j < code.size) :
    ∃ hit, Local code seen [((pc, p), slots)] hit ∧
      hit.map result = (explore code fuel pc p (seenAt p seen) slots).first := by
  induction fuel generalizing pc p seen slots with
  | zero => unfold budget at enough; omega
  | succ fuel ih =>
    let t : Config s := ((pc, p), slots)
    let active := (pc, p) :: seen
    by_cases revisited : (pc, p) ∈ seen
    · exact ⟨none, .skip revisited .empty, by simp [explore, mem_seenAt.mpr revisited, Tree.first]⟩
    have fresh : pc ∉ seenAt p seen := fun h => revisited (mem_seenAt.mp h)
    have step {out} (no : accept code (pc, p) = false)
        (next : Local code active (children code t) out) : Local code seen [t] out :=
      stepLocal revisited no next
    cases hn : code[pc]? with
    | none =>
      refine ⟨none, step (by simp [accept, hn]) ?_, by simp [explore, fresh, hn, Tree.first]⟩
      simpa [children, edges, t, hn] using (Priority.Local.empty : Local code active [] none)
    | some node =>
      have hpc := (Array.getElem?_eq_some_iff.mp hn).choose
      have past' : ∀ k ∈ active, k.2 ≤ p := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Pos.le_refl _
        · exact past k hk
      have nodup' : (seenAt p active).Nodup := by
        simpa [active, List.nodup_cons] using And.intro fresh nodup
      have bounds' : ∀ j ∈ seenAt p active, j < code.size := by
        simpa [active] using And.intro hpc bounds
      have hlen : (seenAt p active).length ≤ code.size := by
        rw [← List.length_range (n := code.size)]
        exact nodup'.length_le_of_subset fun j hj => List.mem_range.mpr (bounds' j hj)
      have stay {next : Nat} {updated : Slots s} :
          ∃ hit, Local code active [((next, p), updated)] hit ∧
            hit.map result = (explore code fuel next p (pc :: seenAt p seen) updated).first := by
        have hlt : budget code.size p (seenAt p active) < budget code.size p (seenAt p seen) := by
          simp only [active, seenAt_cons, List.length_cons, budget] at hlen ⊢
          omega
        simpa [active] using ih next p active updated (by omega) past' nodup' bounds'
      have advance (h : p ≠ s.endPos) {next : Nat} :
          ∃ hit, Local code active [((next, p.next h), slots)] hit ∧
            hit.map result = (explore code fuel next (p.next h) [] slots).first := by
        have strict : ∀ k ∈ active, k.2 < p.next h := fun k hk =>
          Nat.lt_of_le_of_lt (past' k hk) (Pos.lt_next (h := h))
        have reset := seenAt_eq_nil_of_lt strict
        have hlt := bytes_next_lt h
        have hmul := Nat.mul_le_mul_right (code.size + 1)
          (show remaining (p.next h) + 1 ≤ remaining p by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hbudget : budget code.size (p.next h) [] < budget code.size p (seenAt p seen) := by
          simp only [budget, List.length_nil, Nat.sub_zero]
          omega
        simpa [reset] using ih next (p.next h) active slots (by rw [reset]; omega)
          (fun k hk => Pos.le_of_lt (strict k hk)) (by simp [reset]) (by simp [reset])
      have reject (no : accept code (pc, p) = false) (dead : children code t = []) :
          Local code seen [t] none := step no (dead ▸ (Priority.Local.empty : Local code active [] none))
      cases node with
      | done =>
        exact ⟨some t, .found revisited (by simp [accept, hn]), by simp [explore, fresh, hn, Tree.first, result, t]⟩
      | fail =>
        exact ⟨none, reject (by simp [accept, hn]) (by simp [children, edges, t, hn, nodeEdges]),
          by simp [explore, fresh, hn, Tree.first]⟩
      | epsilon next =>
        obtain ⟨hit, loc, eq⟩ := stay (next := next) (updated := slots)
        exact ⟨hit, step (by simp [accept, hn]) (by simpa [children, edges, t, hn, nodeEdges] using loc),
          by simpa [explore, fresh, hn] using eq⟩
      | anchor a next =>
        by_cases test : a.test p
        · obtain ⟨hit, loc, eq⟩ := stay (next := next) (updated := slots)
          exact ⟨hit, step (by simp [accept, hn]) (by simpa [children, edges, t, hn, nodeEdges, test] using loc),
            by simpa [explore, fresh, hn, test] using eq⟩
        · exact ⟨none, reject (by simp [accept, hn]) (by simp [children, edges, t, hn, nodeEdges, test]),
            by simp [explore, fresh, hn, test, Tree.first]⟩
      | char c next =>
        by_cases h : p ≠ s.endPos
        · by_cases test : p.get h = c
          · obtain ⟨hit, loc, eq⟩ := advance h (next := next)
            exact ⟨hit, step (by simp [accept, hn]) (by simpa [children, edges, t, hn, nodeEdges, h, test] using loc),
              by simpa [explore, fresh, hn, h, test] using eq⟩
          · exact ⟨none, reject (by simp [accept, hn]) (by simp [children, edges, t, hn, nodeEdges, h, test]),
              by simp [explore, fresh, hn, h, test, Tree.first]⟩
        · exact ⟨none, reject (by simp [accept, hn]) (by simp [children, edges, t, hn, nodeEdges, h]),
            by simp [explore, fresh, hn, h, Tree.first]⟩
      | split l r =>
        obtain ⟨left, locL, eqL⟩ := stay (next := l) (updated := slots)
        obtain ⟨right, locR, eqR⟩ := stay (next := r) (updated := slots)
        refine ⟨left <|> right, step (by simp [accept, hn]) ?_, ?_⟩
        · simpa [children, edges, t, hn, nodeEdges] using appendLocal locL locR
        · simp only [explore, fresh, hn, ite_false, Tree.first, ← eqL, ← eqR]
          cases left <;> rfl
      | save i next =>
        obtain ⟨hit, loc, eq⟩ := stay (next := next) (updated := fun j => if j = i then some p else slots j)
        exact ⟨hit, step (by simp [accept, hn]) (by simpa [children, edges, t, hn, nodeEdges] using loc),
          by simpa [explore, fresh, hn] using eq⟩
      | sparse cs next =>
        by_cases h : p ≠ s.endPos
        · by_cases test : p.get h ∈ cs
          · obtain ⟨hit, loc, eq⟩ := advance h (next := next)
            exact ⟨hit, step (by simp [accept, hn]) (by simpa [children, edges, t, hn, nodeEdges, h, test] using loc),
              by simpa [explore, fresh, hn, h, test] using eq⟩
          · exact ⟨none, reject (by simp [accept, hn]) (by simp [children, edges, t, hn, nodeEdges, h, test]),
              by simp [explore, fresh, hn, h, test, Tree.first]⟩
        · exact ⟨none, reject (by simp [accept, hn]) (by simp [children, edges, t, hn, nodeEdges, h]),
            by simp [explore, fresh, hn, h, Tree.first]⟩

/-- Entry point for comparing a generic ordered worklist to anchored backtracking. -/
theorem local_firstAt {s : String} (code : Array NFA.Node) (entry : Nat) (p : Pos s) :
    ∃ hit, Local code [] [((entry, p), fun _ => none)] hit ∧
      hit.map result = firstAt code entry p :=
  local_explore code (budget code.size p []) entry p [] (fun _ => none) (Nat.le_refl _) (by simp)
    (by simp [seenAt]) (by simp [seenAt])

theorem local_result_eq_firstAt {s : String} {code : Array NFA.Node} {entry : Nat} {p : Pos s}
    {hit : Option (Config s)} (run : Local code [] [((entry, p), fun _ => none)] hit) :
    hit.map result = firstAt code entry p := by
  obtain ⟨other, localRun, eq⟩ := local_firstAt code entry p
  rw [run.deterministic localRun, eq]

/-- A worklist result has the reference priority when previously visited keys
satisfy the generic coverage invariant. -/
theorem run_result_eq_firstAt {s : String} {code : Array NFA.Node} {entry : Nat} {p : Pos s}
    {seen final : Key s → Prop} {hit : Option (Config s)}
    (run : Priority.Batch Prod.fst (accept code) (children code) seen
      [((entry, p), fun _ => none)] hit final)
    (covered : Priority.Covered Prod.fst (accept code) (children code) [] seen) :
    hit.map result = firstAt code entry p := by
  obtain ⟨other, localRun, eq⟩ := local_firstAt code entry p
  rw [run.eq_local (respectsKey code) covered localRun, eq]

end Regex.Backtracker.Reference

end
