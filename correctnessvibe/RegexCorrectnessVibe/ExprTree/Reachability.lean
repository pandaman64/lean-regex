module

import RegexCorrectnessVibe.Backtracking.Fuel
import Mathlib.Data.Nat.Find

open String (Pos)

namespace Regex.NFA.Semantics.Backtracking

/-- A single control transfer with capture effects erased. -/
inductive Edge {s : String} (code : Array NFA.Node) : Nat → Pos s → Nat → Pos s → Prop where
  | epsilon {pc p next} : code[pc]? = some (.epsilon next) → Edge code pc p next p
  | anchor {pc p a next} : code[pc]? = some (.anchor a next) → a.test p → Edge code pc p next p
  | save {pc p slot next} : code[pc]? = some (.save slot next) → Edge code pc p next p
  | left {pc p l r} : code[pc]? = some (.split l r) → Edge code pc p l p
  | right {pc p l r} : code[pc]? = some (.split l r) → Edge code pc p r p
  | char {pc p c next} (h : p ≠ s.endPos) : code[pc]? = some (.char c next) →
    p.get h = c → Edge code pc p next (p.next h)
  | classes {pc p cs next} (h : p ≠ s.endPos) : code[pc]? = some (.sparse cs next) →
    p.get h ∈ cs → Edge code pc p next (p.next h)

/-- An endpoint-only execution, without a priority or a revisit guard. Its
length gives a measure for removing cycles by taking a shortest execution. -/
inductive Reaches {s : String} (code : Array NFA.Node) (q : Pos s) : Nat → Nat → Pos s → Prop where
  | done {pc} : code[pc]? = some .done → Reaches code q 0 pc q
  | step {pc p next u n} : Edge code pc p next u → Reaches code q n next u →
    Reaches code q (n + 1) pc p

private theorem explore_of_shortest {s : String} {code : Array NFA.Node} {q : Pos s}
    {len pc : Nat} {p : Pos s} (reach : Reaches code q len pc p)
    (shortest : ∀ m < len, ¬ Reaches code q m pc p)
    {fuel : Nat} {seen : List Nat} {slots : Slots s}
    (enough : budget code.size p seen ≤ fuel) (nd : seen.Nodup)
    (bounds : ∀ j ∈ seen, j < code.size)
    (blocked : ∀ j ∈ seen, ∀ m ≤ len, ¬ Reaches code q m j p) :
    ∃ out, (q, out) ∈ (explore code fuel pc p seen slots).leaves := by
  have fresh : pc ∉ seen := fun h => blocked pc h len (Nat.le_refl _) reach
  cases fuel with
  | zero => unfold budget at enough; omega
  | succ fuel =>
    cases reach with
    | done hn => exact ⟨slots, by simp [explore, fresh, hn, Tree.leaves]⟩
    | @step pc p next u n edge tail =>
      have shortTail : ∀ m < n, ¬ Reaches code q m next u :=
        fun m hm t => shortest (m + 1) (by omega) (.step edge t)
      have stay (same : u = p) (bound : pc < code.size) (caps : Slots s) :
          ∃ out, (q, out) ∈ (explore code fuel next p (pc :: seen) caps).leaves := by
        subst u
        obtain ⟨nd', bounds', shrink⟩ := budget_cons p fresh bound nd bounds
        apply explore_of_shortest tail shortTail (by omega) nd' bounds'
        intro j hj m hm
        rcases List.mem_cons.mp hj with rfl | prev
        · exact shortest m (by omega)
        · exact blocked j prev m (by omega)
      have advance (h : p ≠ s.endPos) (same : u = p.next h) :
          ∃ out, (q, out) ∈ (explore code fuel next (p.next h) [] slots).leaves := by
        subst u
        have shrink := budget_next code.size seen h
        exact explore_of_shortest tail shortTail (by omega) (by simp) (by simp) (by simp)
      cases edge with
      | epsilon hn =>
        simpa [explore, fresh, hn] using stay rfl (Array.getElem?_eq_some_iff.mp hn).choose slots
      | anchor hn pass =>
        simpa [explore, fresh, hn, pass] using stay rfl (Array.getElem?_eq_some_iff.mp hn).choose slots
      | save hn =>
        rename_i slot
        simpa [explore, fresh, hn] using stay rfl (Array.getElem?_eq_some_iff.mp hn).choose
          (fun j => if j = slot then some p else slots j)
      | left hn =>
        obtain ⟨out, hit⟩ := stay rfl (Array.getElem?_eq_some_iff.mp hn).choose slots
        exact ⟨out, by simpa [explore, fresh, hn, Tree.leaves] using Or.inl hit⟩
      | right hn =>
        obtain ⟨out, hit⟩ := stay rfl (Array.getElem?_eq_some_iff.mp hn).choose slots
        exact ⟨out, by simpa [explore, fresh, hn, Tree.leaves] using Or.inr hit⟩
      | char hp hn hc => simpa [explore, fresh, hn, hp, hc] using advance hp rfl
      | classes hp hn hc => simpa [explore, fresh, hn, hp, hc] using advance hp rfl
termination_by len

theorem Reaches.explore_has_endpoint {s : String} {code : Array NFA.Node} {q p : Pos s}
    {pc len : Nat} (h : Reaches code q len pc p) :
    ∃ out, (q, out) ∈ (explore code (budget code.size p []) pc p [] (fun _ => none)).leaves := by
  classical
  let ex : ∃ m, Reaches code q m pc p := ⟨len, h⟩
  exact explore_of_shortest (Nat.find_spec ex) (fun m hm => Nat.find_min ex hm)
    (Nat.le_refl _) (by simp) (by simp) (by simp)

end Regex.NFA.Semantics.Backtracking
