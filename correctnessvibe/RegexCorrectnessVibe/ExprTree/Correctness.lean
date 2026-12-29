module

public import RegexCorrectnessVibe.ExprTree.Compile
public import RegexCorrectnessVibe.Backtracking.Slots
public import RegexCorrectnessVibe.Backtracking.Search

open Regex.NFA.Semantics.Backtracking (Tree Slots historySlots firstAt)
set_option autoImplicit false

@[expose]
public section

namespace Regex.Data.Expr.Ordered

private def Cursor.context : Cursor → Context
  | .enter _ ctx | .close _ _ ctx | .back _ _ _ ctx => ctx
  | .accept => []

private theorem inherited_frame {c : Cursor} {ctx : Context} {f : Frame}
    (h : ∃ pre, c.context = pre ++ f :: ctx) : ∃ pre, c.context = pre ++ ctx := by
  obtain ⟨pre, h⟩ := h
  exact ⟨pre ++ [f], by simpa using h⟩

private theorem scoped_child {c : Cursor} {ctx : Context} {f : Frame} (h : c ≠ .accept ∧ ∃ pre, c.context = pre ++ f :: ctx) :
      c ≠ .accept ∧ ∃ pre, c.context = pre ++ ctx :=
  ⟨h.1, inherited_frame h.2⟩

private theorem labels_scoped {c : Cursor} {ctx : Context} {e : Expr}
    (h : c ∈ (cursorOrder ctx e).toList) : c ≠ .accept ∧ ∃ pre, c.context = pre ++ ctx := by
  induction e generalizing ctx with
  | empty | epsilon | anchor | char | classes =>
    simp [cursorOrder] at h
    subst c
    simp [Cursor.context]
  | concat l r il ir =>
    simp only [cursorOrder, Array.toList_append, List.mem_append] at h
    exact h.elim (fun h => scoped_child (ir (by simpa using h))) (fun h => scoped_child (il (by simpa using h)))
  | alternate l r il ir =>
    simp [cursorOrder] at h
    rcases h with h | h | rfl
    · exact scoped_child (il (by simpa using h))
    · exact scoped_child (ir (by simpa using h))
    · simp [Cursor.context]
  | group tag body ih | loop tag greedy body ih =>
    simp [cursorOrder] at h
    rcases h with rfl | h | rfl
    · simp [Cursor.context]
    · exact scoped_child (ih (by simpa using h))
    · simp [Cursor.context]

private theorem not_in_child {c : Cursor} {ctx : Context} {f : Frame} {e : Expr}
    (hc : c.context = ctx) : c ∉ (cursorOrder (f :: ctx) e).toList := by
  intro h
  obtain ⟨pre, eq⟩ := (labels_scoped h).2
  rw [hc] at eq
  have len := congrArg List.length eq
  simp at len
  omega

private theorem siblings_disjoint {ctx : Context} {f g : Frame} {l r : Expr}
    (different : f ≠ g) {a b : Cursor}
    (ha : a ∈ (cursorOrder (f :: ctx) l).toList) (hb : b ∈ (cursorOrder (g :: ctx) r).toList) : a ≠ b := by
  rintro rfl
  obtain ⟨left, hl⟩ := (labels_scoped ha).2
  obtain ⟨right, hr⟩ := (labels_scoped hb).2
  have he : (left ++ [f]) ++ ctx = (right ++ [g]) ++ ctx := by simpa using hl.symm.trans hr
  have last := congrArg List.getLast? (List.append_cancel_right he)
  exact different (by simpa [List.getLast?_append] using last)

private theorem child_nodup {ctx : Context} {f g : Frame} {l r : Expr}
    (hne : f ≠ g) (hl : (cursorOrder (f :: ctx) l).toList.Nodup)
    (hr : (cursorOrder (g :: ctx) r).toList.Nodup) :
    ((cursorOrder (f :: ctx) l).toList ++ (cursorOrder (g :: ctx) r).toList).Nodup :=
  List.nodup_append.mpr ⟨hl, hr, fun _ ha _ hb => siblings_disjoint hne ha hb⟩

private theorem add_end {cs : List Cursor} {c : Cursor} (nd : cs.Nodup) (fresh : c ∉ cs) :
    (cs ++ [c]).Nodup :=
  List.perm_append_comm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, nd⟩)

private theorem order_nodup (ctx : Context) (e : Expr) : (cursorOrder ctx e).toList.Nodup := by
  induction e generalizing ctx with
  | empty | epsilon | anchor | char | classes => simp [cursorOrder]
  | concat l r il ir =>
    simp only [cursorOrder, Array.toList_append]
    exact child_nodup (by intro h; cases h) (ir (.concatRight l :: ctx)) (il (.concatLeft r :: ctx))
  | alternate l r il ir =>
    simp only [cursorOrder, Array.toList_append]
    apply add_end (child_nodup (by intro h; cases h) (il _) (ir _))
    exact fun hm => (List.mem_append.mp hm).elim (not_in_child rfl) (not_in_child rfl)
  | group tag body ih | loop tag greedy body ih =>
    simp only [cursorOrder, Array.toList_append]
    apply add_end (List.nodup_cons.mpr ⟨not_in_child rfl, ih _⟩)
    intro hm
    rcases List.mem_cons.mp hm with eq | hm
    · cases eq
    · exact not_in_child rfl hm

theorem controlTable_nodup (e : Expr) : (controlTable e).toList.Nodup := by
  simp only [controlTable, Array.toList_append]
  exact List.nodup_cons.mpr ⟨fun h => (labels_scoped h).1 rfl, order_nodup [] e⟩

theorem controlTable_injective {e : Expr} {i j : Nat} {c : Cursor}
    (hi : (controlTable e)[i]? = some c) (hj : (controlTable e)[j]? = some c) : i = j := by
  rw [← Array.getElem?_toList] at hi hj
  obtain ⟨bi, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨bj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  exact ((controlTable_nodup e).getElem_inj (hi := bi) (hj := bj)).mp (ei.trans ej.symm)


private def project {s : String} (t : Tree (s.Pos × Writes s)) : Tree (s.Pos × Slots s) :=
  t.bind fun (p, writes) => .done (p, historySlots writes)

private def Visited (e : Expr) (cursors : List Cursor) (pcs : List Nat) : Prop :=
  ∀ i c, (controlTable e)[i]? = some c → (c ∈ cursors ↔ i ∈ pcs)

private theorem Visited.push {e : Expr} {cursors : List Cursor} {pcs : List Nat}
    (hv : Visited e cursors pcs) {pc : Nat} {cur : Cursor} (ha : (controlTable e)[pc]? = some cur) :
    Visited e (cur :: cursors) (pc :: pcs) := by
  intro i c hc
  have eq : c = cur ↔ i = pc := by
    constructor
    · rintro rfl
      exact controlTable_injective hc ha
    · rintro rfl
      exact Option.some.inj (hc.symm.trans ha)
  simp [eq, hv i c hc]

private theorem run_eq_explore {s : String} (e : Expr) (fuel : Nat) {pc : Nat} {cur : Cursor}
    (ha : (controlTable e)[pc]? = some cur) (pos : s.Pos) (visited : List Cursor) (pcs : List Nat)
    (hv : Visited e visited pcs) (writes : Writes s) :
    project (run fuel cur pos visited writes) =
      NFA.Semantics.Backtracking.explore (NFA.compile e).nodes fuel pc pos pcs (historySlots writes.reverse) := by
  induction fuel generalizing pc cur pos visited pcs writes with
  | zero => rfl
  | succ fuel ih =>
    by_cases already : pc ∈ pcs
    · have hcur := (hv pc cur ha).mpr already
      simp [run, NFA.Semantics.Backtracking.explore, hcur, already, project, Tree.bind]
    · have fresh : cur ∉ visited := fun h => already ((hv pc cur ha).mp h)
      simp only [run, NFA.Semantics.Backtracking.explore, already, fresh, ite_false]
      have stay {i c} (h : (controlTable e)[i]? = some c) (w : Writes s) :=
        ih h pos (cur :: visited) (pc :: pcs) (hv.push ha) w
      have read {i c} (h : (controlTable e)[i]? = some c) (hp : pos ≠ s.endPos) :=
        ih h (pos.next hp) [] [] (fun _ _ _ => by simp) writes
      obtain ⟨node, hn, hs⟩ := step_at ha
      rw [hn]
      generalize he : step cur = instr at hs ⊢
      cases hs <;> dsimp only
      case done => rfl
      case fail => rfl
      case epsilon ht => exact stay ht writes
      case anchor ht => split <;> first | exact stay ht writes | rfl
      case char ht =>
        split
        next hp => split <;> first | exact read ht hp | rfl
        next => rfl
      case classes ht =>
        split
        next hp => split <;> first | exact read ht hp | rfl
        next => rfl
      case save ht => simpa [List.reverse_cons] using stay ht ((_, pos) :: writes)
      case fork hl hr =>
        change Tree.fork (project _) (project _) = _
        rw [stay hl writes, stay hr writes]

theorem tree_compile_eq {s : String} (e : Expr) (p : s.Pos) :
    (tree e p).bind (fun (q, writes) => .done (q, historySlots writes)) =
      NFA.Semantics.Backtracking.tree e p := by
  unfold tree NFA.Semantics.Backtracking.tree
  rw [controlTable_size]
  exact run_eq_explore e _ (entry_correspondence e) p [] [] (fun _ _ _ => by simp) []

/-- Compare every successful leaf, including duplicates, in search order. -/
theorem leaves_compile_eq {s : String} (e : Expr) (p : s.Pos) :
    (tree e p).leaves.map (fun (q, w) => (q, historySlots w)) =
      (NFA.Semantics.Backtracking.tree e p).leaves := by
  have project (t : Tree (s.Pos × Writes s)) :
      (t.bind (fun (q, w) => .done (q, historySlots w))).leaves =
        t.leaves.map (fun (q, w) => (q, historySlots w)) := by
    induction t with
    | fail | done => rfl
    | fork l r ihl ihr =>
      simp only [Tree.bind, Tree.leaves, ihl, ihr, List.map_append]
  rw [← project]
  exact congrArg Tree.leaves (tree_compile_eq e p)


theorem first_compile_eq {s : String} (e : Expr) (p : s.Pos) :
    (tree e p).first.map (fun (q, w) => (q, historySlots w)) =
      firstAt (NFA.compile e).nodes (NFA.compile e).start p := by
  have project (t : Tree (s.Pos × Writes s)) :
      (t.bind (fun (q, w) => .done (q, historySlots w))).first =
        t.first.map (fun (q, w) => (q, historySlots w)) := by
    induction t with
    | fail | done => rfl
    | fork l r ihl ihr =>
      simp only [Tree.bind, Tree.first, ihl, ihr]
      cases l.first <;> rfl
  rw [← project, tree_compile_eq, NFA.Semantics.Backtracking.tree_first_eq_firstAt]

private def children : Step → List Cursor
  | .reject | .accept => []
  | .epsilon k | .anchor _ k | .char _ k | .classes _ k | .save _ k => [k]
  | .fork l r => [l, r]

private theorem get_mem {table : Array Cursor} {i : Nat} {c : Cursor} (h : table[i]? = some c) :
    c ∈ table.toList := by
  rw [← Array.getElem?_toList] at h
  exact List.mem_of_getElem? h

private theorem cursor_closed {e : Expr} {c : Cursor} (h : c ∈ (controlTable e).toList) :
    ∀ k ∈ children (step c), k ∈ (controlTable e).toList := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp h
  have hc : (controlTable e)[i]? = some c := by
    rw [← Array.getElem?_toList]
    exact List.getElem?_eq_some_iff.mpr ⟨hi, eq⟩
  obtain ⟨_, _, hs⟩ := step_at hc
  generalize he : step c = instr at hs ⊢
  cases hs with
  | done | fail => simp [children]
  | epsilon ht | anchor ht | char ht | classes ht | save ht =>
    simpa [children] using get_mem ht
  | fork hl hr =>
    intro k hk
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact get_mem hl
    · exact get_mem hr

/-- Sufficient fuel preserves raw writes, before slot projection. -/
private theorem raw_stable {s : String} (e : Expr) (n m : Nat) (c : Cursor) (p : s.Pos)
    (seen : List Cursor) (writes : Writes s) (hc : c ∈ (controlTable e).toList)
    (nd : seen.Nodup) (inside : ∀ k ∈ seen, k ∈ (controlTable e).toList)
    (hn : budget p (controlTable e).size seen ≤ n) (hm : budget p (controlTable e).size seen ≤ m) :
    run n c p seen writes = run m c p seen writes := by
  induction n generalizing m c p seen writes with
  | zero => dsimp [budget] at hn; omega
  | succ n ih =>
    cases m with
    | zero => dsimp [budget] at hm; omega
    | succ m =>
      by_cases visited : c ∈ seen
      · simp [run, visited]
      have nd' : (c :: seen).Nodup := List.nodup_cons.mpr ⟨visited, nd⟩
      have inside' : ∀ k ∈ c :: seen, k ∈ (controlTable e).toList := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | ht
        · exact hc
        · exact inside k ht
      have len := nd'.length_le_of_subset inside'
      have shrink : budget p (controlTable e).size (c :: seen) < budget p (controlTable e).size seen := by
        simp only [budget, Array.length_toList, List.length_cons] at len ⊢
        omega
      have stay {k} (hk : k ∈ children (step c)) (w : Writes s) :
          run n k p (c :: seen) w = run m k p (c :: seen) w :=
        ih m k p (c :: seen) w (cursor_closed hc k hk) nd' inside' (by omega) (by omega)
      have advance {k} (hk : k ∈ children (step c)) (hp : p ≠ s.endPos) :
          run n k (p.next hp) [] writes = run m k (p.next hp) [] writes := by
        have hlt := NFA.Semantics.Backtracking.bytes_next_lt hp
        change s.utf8ByteSize - (p.next hp).offset.byteIdx < s.utf8ByteSize - p.offset.byteIdx at hlt
        have hmul := Nat.mul_le_mul_right ((controlTable e).size + 1) hlt
        rw [Nat.succ_mul] at hmul
        exact ih m k (p.next hp) [] writes (cursor_closed hc k hk) (by simp) (by simp)
          (by dsimp [budget] at *; omega)
          (by dsimp [budget] at *; omega)
      simp only [run, visited, ite_false]
      generalize he : step c = st at stay advance ⊢
      cases st <;> (try dsimp only [children] at stay advance ⊢) <;> try rfl
      case epsilon k => exact stay (k := k) (by simp) writes
      case anchor a k =>
        by_cases pass : a.test p = true
        · simpa only [pass, ite_true] using stay (k := k) (by simp) writes
        · simp [pass]
      case char ch k =>
        by_cases hp : p ≠ s.endPos
        · by_cases hx : p.get hp = ch
          · simpa [hp, hx] using advance (k := k) (by simp) hp
          · simp [hp, hx]
        · simp [hp]
      case classes cs k =>
        by_cases hp : p ≠ s.endPos
        · by_cases hx : p.get hp ∈ cs
          · simpa [hp, hx] using advance (k := k) (by simp) hp
          · simp [hp, hx]
        · simp [hp]
      case save slot k => exact stay (k := k) (by simp) ((slot, p) :: writes)
      case fork l r => rw [stay (k := l) (by simp) writes, stay (k := r) (by simp) writes]

theorem extra_fuel_preserves_writes {s : String} (e : Expr) (p : s.Pos) (n : Nat)
    (h : budget p (controlTable e).size [] ≤ n) : run n (enter e []) p [] [] = tree e p := by
  exact raw_stable e n _ (enter e []) p [] [] (get_mem (entry_correspondence e))
    (by simp) (by simp) h (Nat.le_refl _)

end Regex.Data.Expr.Ordered

end