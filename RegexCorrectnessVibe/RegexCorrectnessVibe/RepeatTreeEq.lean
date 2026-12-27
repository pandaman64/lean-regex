module

public import RegexCorrectnessVibe.FixedProof

open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

def budget {s : String} (size : Nat) (p : Pos s) (seen : List Nat) : Nat :=
  Linden.remaining p * (size + 1) + (size - seen.length) + 1

private theorem bytes_next_lt {s : String} {p : Pos s} (h : p ≠ s.endPos) :
    Linden.remaining (p.next h) < Linden.remaining p := by
  have h₁ : p.offset.byteIdx < (p.next h).offset.byteIdx := by
    simpa [Pos.lt_iff, Pos.Raw.lt_iff] using (Pos.lt_next (h := h))
  have h₂ := Pos.byteIdx_offset_le_utf8ByteSize (p := p.next h)
  unfold Linden.remaining
  omega

/-- Once sufficiently fuelled, the ordered tree does not depend on the fuel.
The invariant tracks both remaining input bytes and unvisited local controls. -/
theorem explore_stable {s : String} {code : Array Control} {n m pc : Nat} {p : Pos s}
    {seen : List Nat} {slots : Slots s} (hn : budget code.size p seen ≤ n)
    (hm : budget code.size p seen ≤ m) (hd : seen.Nodup)
    (hb : ∀ j ∈ seen, j < code.size) :
    explore code n pc p seen slots = explore code m pc p seen slots := by
  induction n generalizing m pc p seen slots with
  | zero => unfold budget at hn; omega
  | succ n ih =>
    cases m with
    | zero => unfold budget at hm; omega
    | succ m =>
      by_cases hp : pc ∈ seen
      · simp [explore, hp]
      cases hc : code[pc]? with
      | none => simp [explore, hp, hc]
      | some instruction =>
        have hpc := (Array.getElem?_eq_some_iff.mp hc).choose
        have hd' : (pc :: seen).Nodup := List.nodup_cons.mpr ⟨hp, hd⟩
        have hb' : ∀ j ∈ pc :: seen, j < code.size := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hpc
          · exact hb j hj
        have hlen : (pc :: seen).length ≤ code.size := by
          rw [← List.length_range (n := code.size)]
          exact hd'.length_le_of_subset (fun j hj => List.mem_range.mpr (hb' j hj))
        have shrink : budget code.size p (pc :: seen) < budget code.size p seen := by
          simp only [budget, List.length_cons] at hlen ⊢
          omega
        have stay {next : Nat} {caps : Slots s} :
            explore code n next p (pc :: seen) caps = explore code m next p (pc :: seen) caps :=
          ih (by omega) (by omega) hd' hb'
        have advance (h : p ≠ s.endPos) {next : Nat} :
            explore code n next (p.next h) [] slots = explore code m next (p.next h) [] slots := by
          have hlt := bytes_next_lt h
          have hmul := Nat.mul_le_mul_right (code.size + 1) (show Linden.remaining (p.next h) + 1 ≤ Linden.remaining p by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have hbudget : budget code.size (p.next h) [] < budget code.size p seen := by
            simp only [budget, List.length_nil, Nat.sub_zero]
            omega
          exact ih (by omega) (by omega) (by simp) (by simp)
        cases instruction <;> simp only [explore, hp, hc, ite_false]
        · exact stay
        · rw [stay, stay]
        · split <;> first | exact stay | rfl
        · split
          next h => split <;> first | exact advance h | rfl
          next => rfl
        · split
          next h => split <;> first | exact advance h | rfl
          next => rfl
        · exact stay

end Regex.Data.Expr.Ordered

namespace Regex.Data.Expr.Ordered

/-- Outgoing edges in a closed prefix never target the appended wrappers. -/
def Control.bounded (size : Nat) : Control → Prop
  | .accept | .reject => True
  | .jump n | .anchor _ n | .char _ n | .classes _ n | .write _ n => n < size
  | .choice l r => l < size ∧ r < size

def Closed (code : Array Control) : Prop :=
  ∀ (i : Nat) (instruction : Control), code[i]? = some instruction → instruction.bounded code.size

/-- A closed prefix cannot reach the appended entry controls, so their visited
bits are irrelevant. Consuming a character resets both visit lists. -/
theorem explore_closed_prefix {s : String} {code extended : Array Control}
    (closed : Closed code) (prefixEq : ∀ i, i < code.size → extended[i]? = code[i]?)
    (fuel pc : Nat) (p : Pos s) (seen₁ seen₂ : List Nat) (slots : Slots s)
    (hpc : pc < code.size) (hseen : ∀ i, i < code.size → (i ∈ seen₁ ↔ i ∈ seen₂)) :
    explore extended fuel pc p seen₁ slots = explore code fuel pc p seen₂ slots := by
  induction fuel generalizing pc p seen₁ seen₂ slots with
  | zero => rfl
  | succ n ih =>
    by_cases hv : pc ∈ seen₁
    · have hv' := (hseen pc hpc).mp hv
      simp [explore, hv, hv']
    · have hv' : pc ∉ seen₂ := fun h => hv ((hseen pc hpc).mpr h)
      have hc' := prefixEq pc hpc
      simp only [explore, hv, hv', ite_false, hc']
      cases hc : code[pc]? with
      | none => rfl
      | some node =>
        have hb := closed pc node hc
        have stay {at' : Nat} {caps : Slots s} (ha : at' < code.size) :
            explore extended n at' p (pc :: seen₁) caps = explore code n at' p (pc :: seen₂) caps :=
          ih at' p _ _ caps ha (by intro i hi; simp [List.mem_cons, hseen i hi])
        have step (h : p ≠ s.endPos) {at' : Nat} (ha : at' < code.size) :
            explore extended n at' (p.next h) [] slots = explore code n at' (p.next h) [] slots :=
          ih at' (p.next h) [] [] slots ha (by simp)
        cases node <;> simp only [Control.bounded] at hb <;> dsimp only
        · exact stay hb
        · rw [stay hb.1, stay hb.2]
        · split <;> first | exact stay hb | rfl
        · split
          next h => split <;> first | exact step h hb | rfl
          next => rfl
        · split
          next h => split <;> first | exact step h hb | rfl
          next => rfl
        · exact stay hb

end Regex.Data.Expr.Ordered

namespace Regex.Data.Expr.Ordered

/-- Inserting the lazy optional's epsilon arm at address 1 keeps the
accept instruction at 0 and moves every other instruction by one. -/
def shift (i : Nat) : Nat := if i = 0 then 0 else i + 1

private theorem shift_inj {i j : Nat} : shift i = shift j ↔ i = j := by
  unfold shift
  split <;> split <;> omega

def Control.shift : Control → Control
  | .accept => .accept
  | .reject => .reject
  | .jump n => .jump (Ordered.shift n)
  | .choice l r => .choice (Ordered.shift l) (Ordered.shift r)
  | .anchor a n => .anchor a (Ordered.shift n)
  | .char c n => .char c (Ordered.shift n)
  | .classes c n => .classes c (Ordered.shift n)
  | .write i n => .write i (Ordered.shift n)

structure Shifted (a b : Array Control) : Prop where
  pos : 0 < a.size
  size : b.size = a.size + 1
  code : ∀ i, i < a.size → b[shift i]? = a[i]?.map Control.shift

variable {a b : Array Control}

namespace Shifted

theorem emit (h : Shifted a b) (x : Control) :
    Shifted (a.push x) (b.push x.shift) ∧ b.size = shift a.size := by
  have hs : b.size = shift a.size := by simp [shift, h.size, Nat.ne_of_gt h.pos]
  refine ⟨⟨by simp, by simp [h.size, Nat.add_comm], ?_⟩, hs⟩
  intro i hi
  have hil : i < a.size ∨ i = a.size := by simp at hi; omega
  rcases hil with hil | rfl
  · have hn : shift i ≠ b.size := by intro hh; exact (Nat.ne_of_lt hil) (shift_inj.mp (hh.trans hs))
    simp [Array.getElem?_push, hn, show i ≠ a.size by omega, h.code i hil]
  · rw [← hs, Array.getElem?_push_size, Array.getElem?_push_size]; rfl

theorem patch (h : Shifted a b) {i : Nat} (hi : i < a.size) (x : Control) :
    Shifted (a.setIfInBounds i x) (b.setIfInBounds (shift i) x.shift) := by
  refine ⟨by simpa using h.pos, by simpa using h.size, ?_⟩
  intro j hj
  have hj' : j < a.size := by simpa using hj
  by_cases eq : i = j
  · subst j
    have hi' : shift i < b.size := by unfold shift; rw [h.size]; split <;> omega
    simp [hi, hi']
  · have hne : shift i ≠ shift j := fun h => eq (shift_inj.mp h)
    rw [Array.getElem?_setIfInBounds_ne eq, Array.getElem?_setIfInBounds_ne hne]
    exact h.code j hj'

end Shifted

private theorem shift_choose (g : Bool) (i j : Nat) :
    (choose g i j).shift = choose g (shift i) (shift j) := by cases g <;> rfl

private theorem lower_size (e : Expr) (a : Array Control) (k : Nat) :
    a.size < (lower a k e).code.size := by
  induction e generalizing a k <;> simp only [lower, emit, Array.size_push, Array.size_setIfInBounds]
  case group tag e ih => have h := ih (a.push (.write (2 * tag + 1) k)) a.size; simp at h; omega
  case concat l r ihl ihr => exact Nat.lt_trans (ihr _ _) (ihl _ _)
  case alternate l r ihl ihr => have h := Nat.lt_trans (ihl a k) (ihr (lower a k l).code k); omega
  case star greedy e ih => have h := ih (a.push .reject) a.size; simp at h; omega
  all_goals omega

private theorem push_preserves (a : Array Control) (x : Control) {i : Nat} (hi : i < a.size) :
    (a.push x)[i]? = a[i]? := by
  simp only [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hi)]

private theorem lower_prefix (e : Expr) (a : Array Control) (k i : Nat) (hi : i < a.size) :
    (lower a k e).code[i]? = a[i]? := by
  induction e generalizing a k with
  | empty | epsilon | char | classes | anchor => exact push_preserves _ _ hi
  | group tag e ih =>
    simp only [lower, emit]
    have hbase : i < (a.push (.write (2 * tag + 1) k)).size := by simp; omega
    have hb := Nat.lt_trans hbase (lower_size e _ a.size)
    rw [push_preserves _ _ hb, ih _ _ hbase, push_preserves _ _ hi]
  | concat l r ihl ihr =>
    simp only [lower]
    rw [ihl _ _ (Nat.lt_trans hi (lower_size r a k)), ihr _ _ hi]
  | alternate l r ihl ihr =>
    simp only [lower, emit]
    have hl := Nat.lt_trans hi (lower_size l a k)
    have hr := Nat.lt_trans hl (lower_size r (lower a k l).code k)
    rw [push_preserves _ _ hr, ihr _ _ hl, ihl _ _ hi]
  | star g e ih =>
    simp only [lower, emit]
    have hbase : i < (a.push Control.reject).size := by simp; omega
    have hb := Nat.lt_trans hbase (lower_size e _ a.size)
    rw [Array.getElem?_setIfInBounds_ne (Nat.ne_of_gt hi), push_preserves _ _ hb,
      ih _ _ hbase, push_preserves _ _ hi]

theorem lower_shift (e : Expr) (h : Shifted a b) (k : Nat) :
    Shifted (lower a k e).code (lower b (shift k) e).code ∧
      (lower b (shift k) e).entry = shift (lower a k e).entry := by
  induction e generalizing a b k with
  | empty => exact h.emit .reject
  | epsilon => exact h.emit (.jump k)
  | char c => exact h.emit (.char c k)
  | classes cs => exact h.emit (.classes cs k)
  | anchor x => exact h.emit (.anchor x k)
  | group tag e ih =>
    have ⟨hc, he⟩ := h.emit (.write (2 * tag + 1) k)
    obtain ⟨hb, he'⟩ := ih hc a.size
    simp only [Control.shift] at hb he'
    simp only [lower, emit]
    rw [he, he']
    exact hb.emit (.write (2 * tag) (lower (a.push (.write (2 * tag + 1) k)) a.size e).entry)
  | concat l r ihl ihr =>
    obtain ⟨hr, he⟩ := ihr h k
    simp only [lower]
    rw [he]
    exact ihl hr _
  | alternate l r ihl ihr =>
    obtain ⟨hl, hel⟩ := ihl h k
    obtain ⟨hr, her⟩ := ihr hl k
    simp only [lower, emit]
    rw [hel, her]
    exact hr.emit (.choice (lower a k l).entry (lower (lower a k l).code k r).entry)
  | star greedy e ih =>
    obtain ⟨hs, he⟩ := h.emit .reject
    obtain ⟨hb, he'⟩ := ih hs a.size
    simp only [Control.shift] at hb he'
    have hi : a.size < (lower (a.push .reject) a.size e).code.size := by
      have hh := lower_size e (a.push .reject) a.size
      simp at hh
      omega
    simp only [lower, emit]
    rw [he, he', ← shift_choose]
    have hp := hb.emit (choose greedy (lower (a.push .reject) a.size e).entry k)
    exact ⟨hp.1.patch (by simpa using Nat.lt_succ_of_lt hi) _, hp.2⟩

/-- A renumbered closed component runs identically even when the larger
program also contains entry wrappers outside the image of `shift`. -/
theorem explore_shift {s : String} {code larger : Array Control}
    (closed : Closed code) (look : ∀ i, i < code.size → larger[shift i]? = code[i]?.map Control.shift)
    (fuel pc : Nat) (p : Pos s) (seen₁ seen₂ : List Nat) (slots : Slots s)
    (hpc : pc < code.size) (hseen : ∀ i, i < code.size → (shift i ∈ seen₁ ↔ i ∈ seen₂)) :
    explore larger fuel (shift pc) p seen₁ slots = explore code fuel pc p seen₂ slots := by
  induction fuel generalizing pc p seen₁ seen₂ slots with
  | zero => rfl
  | succ n ih =>
    by_cases hv : pc ∈ seen₂
    · have hv' := (hseen pc hpc).mpr hv
      simp [explore, hv, hv']
    · have hv' : shift pc ∉ seen₁ := fun h => hv ((hseen pc hpc).mp h)
      simp only [explore, hv, hv', ite_false, look pc hpc]
      cases eq : code[pc]? with
      | none => rfl
      | some node =>
        have hb := closed pc node eq
        have stay {j : Nat} {caps : Slots s} (hj : j < code.size) :
            explore larger n (shift j) p (shift pc :: seen₁) caps = explore code n j p (pc :: seen₂) caps :=
          ih j p _ _ caps hj (by intro i hi; simp [List.mem_cons, shift_inj, hseen i hi])
        have step (h : p ≠ s.endPos) {j : Nat} (hj : j < code.size) :
            explore larger n (shift j) (p.next h) [] slots = explore code n j (p.next h) [] slots :=
          ih j (p.next h) [] [] slots hj (by simp)
        cases node <;> simp only [Control.bounded] at hb <;> dsimp only [Option.map, Control.shift]
        · exact stay hb
        · rw [stay hb.1, stay hb.2]
        · split <;> first | exact stay hb | rfl
        · split
          next h => split <;> first | exact step h hb | rfl
          next => rfl
        · split
          next h => split <;> first | exact step h hb | rfl
          next => rfl
        · exact stay hb

end Regex.Data.Expr.Ordered

namespace Regex.Data.Expr.Fixed

open Ordered

private theorem fixed_lower_size (e : Term) (a : Array Control) (k : Nat) :
    a.size < (lower a k e).code.size := by
  induction e generalizing a k <;> simp only [lower, emit, Array.size_push, Array.size_setIfInBounds]
  case atom e => exact Ordered.lower_size e a k
  case group tag e ih => have h := ih (a.push (.write (2 * tag + 1) k)) a.size; simp at h; omega
  case concat l r ihl ihr => exact Nat.lt_trans (ihr _ _) (ihl _ _)
  case alternate l r ihl ihr => have h := Nat.lt_trans (ihl a k) (ihr (lower a k l).code k); omega
  case loop required greedy e ih => have h := ih (a.push .reject) a.size; simp at h; omega

private theorem fixed_lower_prefix (e : Term) (a : Array Control) (k i : Nat) (hi : i < a.size) :
    (lower a k e).code[i]? = a[i]? := by
  induction e generalizing a k with
  | atom e => exact Ordered.lower_prefix e a k i hi
  | group tag e ih =>
    simp only [lower, emit]
    have hbase : i < (a.push (.write (2 * tag + 1) k)).size := by simp; omega
    have hb := Nat.lt_trans hbase (fixed_lower_size e _ a.size)
    rw [Ordered.push_preserves _ _ hb, ih _ _ hbase, Ordered.push_preserves _ _ hi]
  | concat l r ihl ihr =>
    simp only [lower]
    rw [ihl _ _ (Nat.lt_trans hi (fixed_lower_size r a k)), ihr _ _ hi]
  | alternate l r ihl ihr =>
    simp only [lower, emit]
    have hl := Nat.lt_trans hi (fixed_lower_size l a k)
    have hr := Nat.lt_trans hl (fixed_lower_size r (lower a k l).code k)
    rw [Ordered.push_preserves _ _ hr, ihr _ _ hl, ihl _ _ hi]
  | loop required g e ih =>
    simp only [lower, emit]
    have hbase : i < (a.push Control.reject).size := by simp; omega
    have hb := Nat.lt_trans hbase (fixed_lower_size e _ a.size)
    rw [Ordered.push_preserves _ _ (by simpa using hb),
      Array.getElem?_setIfInBounds_ne (Nat.ne_of_gt hi), ih _ _ hbase, Ordered.push_preserves _ _ hi]

private theorem fixed_lower_shift (e : Term) {a b : Array Control} (h : Shifted a b) (k : Nat) :
    Shifted (lower a k e).code (lower b (shift k) e).code ∧
      (lower b (shift k) e).entry = shift (lower a k e).entry := by
  induction e generalizing a b k with
  | atom e => exact Ordered.lower_shift e h k
  | group tag e ih =>
    have ⟨hc, he⟩ := h.emit (.write (2 * tag + 1) k)
    obtain ⟨hb, he'⟩ := ih hc a.size
    simp only [Control.shift] at hb he'
    simp only [lower, emit]
    rw [he, he']
    exact hb.emit (.write (2 * tag) (lower (a.push (.write (2 * tag + 1) k)) a.size e).entry)
  | concat l r ihl ihr =>
    obtain ⟨hr, he⟩ := ihr h k
    simp only [lower]
    rw [he]
    exact ihl hr _
  | alternate l r ihl ihr =>
    obtain ⟨hl, hel⟩ := ihl h k
    obtain ⟨hr, her⟩ := ihr hl k
    simp only [lower, emit]
    rw [hel, her]
    exact hr.emit (.choice (lower a k l).entry (lower (lower a k l).code k r).entry)
  | loop required greedy e ih =>
    obtain ⟨hs, he⟩ := h.emit .reject
    obtain ⟨hb, he'⟩ := ih hs a.size
    simp only [Control.shift] at hb he'
    have hi : a.size < (lower (a.push .reject) a.size e).code.size := by
      have hh := fixed_lower_size e (a.push .reject) a.size
      simp at hh
      omega
    simp only [lower, emit]
    rw [he, he', ← Ordered.shift_choose]
    let entry := (lower (a.push .reject) a.size e).entry
    have hp := hb.patch hi (choose greedy entry k)
    cases required
    · exact hp.emit (choose greedy entry k)
    · exact hp.emit (.jump entry)

private def core (greedy : Bool) (e : Term) : Graph :=
  let body := lower #[.accept, .reject] 1 e
  { body with code := body.code.setIfInBounds 1 (choose greedy body.entry 0) }

private theorem closed_fromNFA {nfa : Regex.NFA} (wf : nfa.WellFormed) :
    Closed (fromNFA nfa).code := by
  intro i node h
  have hget : (nfa.nodes.map fromNode)[i]? = some node := h
  rw [Array.getElem?_map] at hget
  cases eq : nfa.nodes[i]? with
  | none => simp [eq] at hget
  | some ins =>
    have hn := Array.getElem?_eq_some_iff.mp eq
    have hb := wf.inBounds' i hn.choose hn.choose_spec
    simp [eq] at hget
    subst node
    cases ins <;> simp_all [Control.bounded, fromNFA, fromNode, Regex.NFA.Node.inBounds, Regex.NFA.size]

private theorem core_bounds (greedy : Bool) (e : Term) :
    Closed (core greedy e).code ∧ (core greedy e).entry < (core greedy e).code.size ∧ 0 < (core greedy e).code.size := by
  let base : Regex.NFA := ⟨#[.done, .fail]⟩
  let body := pushFixed base 1 e
  have hw : body.WellFormed := pushFixed_wf e base 1 (by decide) (by decide)
  let patched : Regex.NFA := ⟨body.nodes.setIfInBounds 1 (splitNode greedy body.start 0)⟩
  have hp : patched.WellFormed := patch_wf body hw 1 _
    (by cases greedy <;> simp [splitNode, hw.start_lt, hw.size_lt])
  have eq : core greedy e = fromNFA patched := by
    have ht := lower_eq_compile e base 1
    have ht' : lower #[.accept, .reject] 1 e = fromNFA body := by
      simpa [base, body, fromNode] using ht
    unfold core
    rw [ht']
    cases greedy <;> simp [patched, splitNode, choose, fromNFA, fromNode, Regex.NFA.start, Regex.NFA.size]
  rw [eq]
  refine ⟨closed_fromNFA hp, ?_, ?_⟩
  · simpa [fromNFA, Regex.NFA.size] using hp.start_lt
  · simpa [fromNFA, Regex.NFA.size] using hp.size_lt

private theorem greedy_star_graph (e : Term) :
    graph (.loop false true e) = emit (core true e).code (.choice (core true e).entry 0) := by
  simp [graph, lower, core, emit, choose]

private theorem greedy_optional_graph (e : Term) :
    graph (optional true (.loop true true e)) =
      emit (((core true e).code.push (.jump (core true e).entry)).push (.jump 0))
        (.choice (core true e).code.size ((core true e).code.size + 1)) := by
  simp [graph, optional, lower, Ordered.lower, core, emit, choose]

/-- Greedy star and optional greedy plus have exactly the same ordered tree,
including failing branches, UTF-8 endpoints, and all capture slots. -/
theorem greedy_star_tree_eq_optional_plus {s : String} (e : Term) (p : Pos s) :
    searchTree (.loop false true e) p = searchTree (optional true (.loop true true e)) p := by
  obtain ⟨hc, he, hz⟩ := core_bounds true e
  let c := (core true e).code
  let entry := (core true e).entry
  let a := c.push (.choice entry 0)
  let b := ((c.push (.jump entry)).push (.jump 0)).push (.choice c.size (c.size + 1))
  let n := (Linden.remaining p + 1) * (c.size + 2) - 1
  let m := (Linden.remaining p + 1) * (c.size + 4) - 2
  have hn : budget c.size p [] ≤ n := by
    dsimp [n]
    simp only [budget, List.length_nil, Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have hm : budget c.size p [] ≤ m := by
    dsimp [m]
    simp only [budget, List.length_nil, Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have na : (Linden.remaining p + 1) * (a.size + 1) = n + 1 := by
    simp only [a, Array.size_push, n, Nat.add_assoc, Nat.reduceAdd, Nat.add_mul, Nat.one_mul]
    omega
  have mb : (Linden.remaining p + 1) * (b.size + 1) = m + 1 + 1 := by
    simp only [b, Array.size_push, m, Nat.add_assoc, Nat.reduceAdd, Nat.add_mul, Nat.one_mul]
    omega
  have ha (i : Nat) (hi : i < c.size) : a[i]? = c[i]? := by
    simp only [a, Array.getElem?_push, ite_eq_right (show i ≠ c.size by omega)]
  have hb (i : Nat) (hi : i < c.size) : b[i]? = c[i]? := by
    simp only [b, Array.getElem?_push, Array.size_push, ite_eq_right (show i ≠ c.size + 1 + 1 by omega),
      ite_eq_right (show i ≠ c.size + 1 by omega), ite_eq_right (show i ≠ c.size by omega)]
  have astep (i : Nat) (hi : i < c.size) :
      explore a n i p [c.size] (fun _ => none) = explore c n i p [] (fun _ => none) :=
    explore_closed_prefix hc ha _ _ _ _ _ _ hi (by intro j hj; change j < c.size at hj; simp [show j ≠ c.size by omega])
  have bstep (i : Nat) (hi : i < c.size) (j : Nat) (hj : c.size ≤ j) :
      explore b m i p [j, c.size + 2] (fun _ => none) = explore c m i p [] (fun _ => none) :=
    explore_closed_prefix hc hb _ _ _ _ _ _ hi (by intro k hk; change k < c.size at hk; simp [show k ≠ j by omega, show k ≠ c.size + 2 by omega])
  have stable (i : Nat) :
      explore c n i p [] (fun _ => none) = explore c m i p [] (fun _ => none) :=
    explore_stable hn hm (by simp) (by simp)
  simp only [searchTree, greedy_star_graph, greedy_optional_graph, emit]
  change explore a ((Linden.remaining p + 1) * (a.size + 1)) c.size p [] (fun _ => none) =
    explore b ((Linden.remaining p + 1) * (b.size + 1)) ((c.push (.jump entry)).push (.jump 0)).size p [] (fun _ => none)
  rw [na, mb]
  rw [show ((c.push (.jump entry)).push (.jump 0)).size = c.size + 2 by simp]
  have aroot : a[c.size]? = some (.choice entry 0) := by simp [a]
  have broot : b[c.size + 2]? = some (.choice c.size (c.size + 1)) := by
    simp only [b, Array.getElem?_push, Array.size_push, Nat.add_assoc, Nat.reduceAdd, ite_true]
  have bleft : b[c.size]? = some (.jump entry) := by
    simp only [b, Array.getElem?_push, Array.size_push, ite_eq_right (show c.size ≠ c.size + 1 + 1 by omega),
      ite_eq_right (show c.size ≠ c.size + 1 by omega), ite_true]
  have bright : b[c.size + 1]? = some (.jump 0) := by
    simp only [b, Array.getElem?_push, Array.size_push,
      ite_eq_right (show c.size + 1 ≠ c.size + 1 + 1 by omega), ite_true]
  have h₁ : c.size ≠ c.size + 2 := by omega
  have h₂ : c.size + 1 ≠ c.size + 2 := by omega
  simp only [explore, List.not_mem_nil, h₁, h₂, List.mem_singleton, ite_false, aroot, broot, bleft, bright]
  rw [astep _ he, astep _ hz, bstep _ he _ (by omega), bstep _ hz _ (by omega), stable entry, stable 0]

private def lazyCore (e : Term) : Graph :=
  let body := lower #[.accept, .jump 0, .reject] 2 e
  { body with code := body.code.setIfInBounds 2 (.choice 0 body.entry) }

private theorem lazy_core_shift (e : Term) :
    Shifted (core false e).code (lazyCore e).code ∧ (lazyCore e).entry = shift (core false e).entry := by
  have base : Shifted #[.accept, .reject] #[.accept, .jump 0, .reject] := by
    refine ⟨by decide, by decide, ?_⟩
    intro i hi
    have hh : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hh with rfl | rfl <;> rfl
  obtain ⟨hb, he⟩ := fixed_lower_shift e base 1
  change Shifted (lower #[.accept, .reject] 1 e).code (lower #[.accept, .jump 0, .reject] 2 e).code at hb
  change (lower #[.accept, .jump 0, .reject] 2 e).entry = shift (lower #[.accept, .reject] 1 e).entry at he
  have hsize := fixed_lower_size e #[.accept, .reject] 1
  have hi : 1 < (lower #[.accept, .reject] 1 e).code.size := by simp at hsize; omega
  have hp := hb.patch hi (.choice 0 (lower #[.accept, .reject] 1 e).entry)
  refine ⟨?_, he⟩
  simpa only [core, lazyCore, choose, Bool.false_eq_true, ite_false, he, Control.shift,
    show shift 0 = 0 from rfl, show shift 1 = 2 from rfl] using hp

private theorem lazy_star_graph (e : Term) :
    graph (.loop false false e) = emit (core false e).code (.choice 0 (core false e).entry) := by
  simp [graph, lower, core, emit, choose]

private theorem lazy_optional_graph (e : Term) :
    graph (optional false (.loop true false e)) =
      emit ((lazyCore e).code.push (.jump (lazyCore e).entry)) (.choice 1 (lazyCore e).code.size) := by
  simp [graph, optional, lower, Ordered.lower, lazyCore, emit, choose]

/-- Lazy star has exactly the same ordered tree as a lazy optional enclosing
lazy plus. The first allocated epsilon arm accounts for the address shift. -/
theorem lazy_star_tree_eq_optional_plus {s : String} (e : Term) (p : Pos s) :
    searchTree (.loop false false e) p = searchTree (optional false (.loop true false e)) p := by
  obtain ⟨hc, he, hz⟩ := core_bounds false e
  obtain ⟨rel, hent⟩ := lazy_core_shift e
  let c := (core false e).code
  let d := (lazyCore e).code
  let entry := (core false e).entry
  have hd : d.size = c.size + 1 := rel.size
  let a := c.push (.choice 0 entry)
  let b := (d.push (.jump (shift entry))).push (.choice 1 d.size)
  let n := (Linden.remaining p + 1) * (c.size + 2) - 1
  let m := (Linden.remaining p + 1) * (c.size + 4) - 2
  have hn : budget c.size p [] ≤ n := by
    dsimp [n]
    simp only [budget, List.length_nil, Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have hm : budget c.size p [] ≤ m := by
    dsimp [m]
    simp only [budget, List.length_nil, Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have na : (Linden.remaining p + 1) * (a.size + 1) = n + 1 := by
    simp only [a, Array.size_push, n, Nat.add_assoc, Nat.reduceAdd, Nat.add_mul, Nat.one_mul]
    omega
  have mb : (Linden.remaining p + 1) * (b.size + 1) = m + 1 + 1 := by
    simp only [b, Array.size_push, hd, m, Nat.add_assoc, Nat.reduceAdd, Nat.add_mul, Nat.one_mul]
    omega
  have ha (i : Nat) (hi : i < c.size) : a[i]? = c[i]? := by
    simp only [a, Array.getElem?_push, ite_eq_right (show i ≠ c.size by omega)]
  have hshift (i : Nat) (hi : i < c.size) : shift i < d.size := by
    unfold shift; split <;> omega
  have hb (i : Nat) (hi : i < c.size) : b[shift i]? = c[i]?.map Control.shift := by
    have hs := hshift i hi
    simp only [b, Array.getElem?_push, Array.size_push, ite_eq_right (show shift i ≠ d.size + 1 by omega),
      ite_eq_right (show shift i ≠ d.size by omega)]
    exact rel.code i hi
  have astep (i : Nat) (hi : i < c.size) :
      explore a n i p [c.size] (fun _ => none) = explore c n i p [] (fun _ => none) :=
    explore_closed_prefix hc ha _ _ _ _ _ _ hi (by intro j hj; change j < c.size at hj; simp [show j ≠ c.size by omega])
  have bstep (i : Nat) (hi : i < c.size) (j : Nat) (hj : j = 1 ∨ d.size ≤ j) :
      explore b m (shift i) p [j, d.size + 1] (fun _ => none) = explore c m i p [] (fun _ => none) :=
    explore_shift hc hb _ _ _ _ _ _ hi (by
      intro k hk
      have hs := hshift k hk
      have hne : shift k ≠ j := by
        rcases hj with rfl | hj
        · unfold shift; split <;> omega
        · omega
      simp [hne, show shift k ≠ d.size + 1 by omega])
  have stable (i : Nat) :
      explore c n i p [] (fun _ => none) = explore c m i p [] (fun _ => none) :=
    explore_stable hn hm (by simp) (by simp)
  simp only [searchTree, lazy_star_graph, lazy_optional_graph, emit, hent]
  change explore a ((Linden.remaining p + 1) * (a.size + 1)) c.size p [] (fun _ => none) =
    explore b ((Linden.remaining p + 1) * (b.size + 1)) (d.push (.jump (shift entry))).size p [] (fun _ => none)
  rw [na, mb, Array.size_push]
  have aroot : a[c.size]? = some (.choice 0 entry) := by simp [a]
  have broot : b[d.size + 1]? = some (.choice 1 d.size) := by
    simp only [b, Array.getElem?_push, Array.size_push, ite_true]
  have hpos : 1 < d.size := by change 0 < c.size at hz; omega
  have dleft : d[1]? = some (.jump 0) := by
    simp only [d, lazyCore]
    rw [Array.getElem?_setIfInBounds_ne (by decide), fixed_lower_prefix e _ 2 1 (by decide)]
    rfl
  have bleft : b[1]? = some (.jump 0) := by
    simp only [b, Array.getElem?_push, Array.size_push, ite_eq_right (show 1 ≠ d.size + 1 by omega),
      ite_eq_right (show 1 ≠ d.size by omega), dleft]
  have bright : b[d.size]? = some (.jump (shift entry)) := by
    simp only [b, Array.getElem?_push, Array.size_push,
      ite_eq_right (show d.size ≠ d.size + 1 by omega), ite_true]
  simp only [explore, List.not_mem_nil, show 1 ≠ d.size + 1 by omega, show d.size ≠ d.size + 1 by omega,
    List.mem_singleton, ite_false, aroot, broot, bleft, bright]
  have zero : shift 0 = 0 := rfl
  rw [astep _ hz, astep _ he, ← zero, bstep 0 hz 1 (.inl rfl), bstep entry he d.size (.inr (Nat.le_refl _)), zero, stable 0, stable entry]

/-- At a supplied start position, star and optional plus have identical full
search trees as whole terms when both use the same greediness. This does not
assert equivalence in arbitrary contexts or equality with PikeVM. -/
theorem star_tree_eq_optional_plus {s : String} (e : Term) (greedy : Bool) (p : Pos s) :
    searchTree (.loop false greedy e) p = searchTree (optional greedy (.loop true greedy e)) p := by
  cases greedy
  · exact lazy_star_tree_eq_optional_plus e p
  · exact greedy_star_tree_eq_optional_plus e p

end Regex.Data.Expr.Fixed

end
