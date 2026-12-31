module

public import RegexCorrectnessVibe.ExprTree.Fragment
import all RegexCorrectnessVibe.ExprTree.Basic

open Regex.NFA.Semantics.Backtracking
open Regex.Data

@[expose] public section

namespace Regex.Data.Expr.Ordered.Direct

open Regex (NFA)
variable {s : String}

private theorem fresh_cons_outside {I : Region} {pc seen} (h : ¬ I pc)
    (fresh : Fresh I seen) : Fresh I (pc :: seen) := by
  intro j hj hi
  rcases List.mem_cons.mp hj with rfl | hj
  · exact h hi
  · exact fresh j hj hi

private theorem cons_agrees {I : Region} {pc seen} (h : ¬ I pc) :
    ∀ j, I j → (j ∈ seen ↔ j ∈ pc :: seen) := by
  intro j hj
  simp [show j ≠ pc from fun he => h (he ▸ hj)]

private theorem outside_cons {I : Region} {pc seen} (h : I pc) : Outside I seen (pc :: seen) :=
  fun j hj => (cons_agrees (I := fun j => ¬ I j) (not_not_intro h) j hj).symm

private theorem mem_bind_done {α β : Type} {t : Tree α} {x : α} (hx : x ∈ t.leaves)
    {k : α → Tree β} {y : β} (hy : y ∈ (k x).leaves) : y ∈ (t.bind k).leaves := by
  induction t with
  | fail => simp [Tree.leaves] at hx
  | done a => simpa only [Tree.bind, List.mem_singleton.mp hx] using hy
  | fork l r ihl ihr =>
    simp only [Tree.leaves, List.mem_append] at hx
    simp only [Tree.bind, Tree.leaves, List.mem_append]
    exact hx.elim (fun h => Or.inl (ihl h)) (fun h => Or.inr (ihr h))

private theorem run_fail {code : Array NFA.Node} {entry : Nat} {p : s.Pos} {seen}
    {slots : Slots s} (node : code[entry]? = some .fail) :
    run code entry p seen slots = .fail := by
  unfold run
  cases budget code.size p seen with
  | zero => rfl
  | succ n => by_cases e : entry ∈ seen <;> simp [explore, e, node]

theorem run_anchor {code : Array NFA.Node} {entry out : Nat} {p : s.Pos} {seen}
    {slots : Slots s} {a} (node : code[entry]? = some (.anchor a out))
    (v : Valid code seen) (fresh : entry ∉ seen) (bound : entry < code.size) :
    run code entry p seen slots = if a.test p then run code out p (entry :: seen) slots else .fail := by
  obtain ⟨hd, hb, lt⟩ := budget_cons p fresh bound v.1 v.2
  unfold run
  cases he : budget code.size p seen with
  | zero => omega
  | succ n =>
    have h := Nat.le_of_lt_succ (he ▸ lt)
    simp [explore, fresh, node, explore_stable (pc := out) (slots := slots) h (Nat.le_refl _) hd hb]

private theorem run_save {code : Array NFA.Node} {entry out i : Nat} {p : s.Pos} {seen}
    {slots : Slots s} (node : code[entry]? = some (.save i out))
    (v : Valid code seen) (fresh : entry ∉ seen) (bound : entry < code.size) :
    run code entry p seen slots = run code out p (entry :: seen) (replay slots [(i,p)]) := by
  obtain ⟨hd, hb, lt⟩ := budget_cons p fresh bound v.1 v.2
  unfold run
  cases he : budget code.size p seen with
  | zero => omega
  | succ n =>
    have h := Nat.le_of_lt_succ (he ▸ lt)
    simpa [explore, fresh, node, replay] using
      explore_stable (pc := out) (slots := replay slots [(i,p)]) h (Nat.le_refl _) hd hb

theorem run_char {code : Array NFA.Node} {entry out : Nat} {p : s.Pos} {seen}
    {slots : Slots s} {c} (node : code[entry]? = some (.char c out)) (fresh : entry ∉ seen) :
    run code entry p seen slots = if h : p ≠ s.endPos then
      if p.get h == c then run code out (p.next h) [] slots else .fail else .fail := by
  unfold run
  cases he : budget code.size p seen with
  | zero => simp [budget] at he
  | succ n =>
    simp only [explore, fresh, ite_false, node, beq_iff_eq]
    split
    next h =>
      have h' := Nat.le_of_lt_succ (he ▸ budget_next code.size seen h)
      rw [explore_stable (pc := out) (slots := slots) h' (Nat.le_refl _) (by simp) (by simp)]
    next => rfl

theorem run_sparse {code : Array NFA.Node} {entry out : Nat} {p : s.Pos} {seen}
    {slots : Slots s} {cs} (node : code[entry]? = some (.sparse cs out)) (fresh : entry ∉ seen) :
    run code entry p seen slots = if h : p ≠ s.endPos then
      if decide (p.get h ∈ cs) then run code out (p.next h) [] slots else .fail else .fail := by
  unfold run
  cases he : budget code.size p seen with
  | zero => simp [budget] at he
  | succ n =>
    simp only [explore, fresh, ite_false, node, decide_eq_true_eq]
    split
    next h =>
      have h' := Nat.le_of_lt_succ (he ▸ budget_next code.size seen h)
      rw [explore_stable (pc := out) (slots := slots) h' (Nat.le_refl _) (by simp) (by simp)]
    next => rfl

def stayMeaning (ok : s.Pos → Bool) : Meaning s :=
  fun p _ => if ok p then .done ⟨p, [], none⟩ else .fail

def stayBody {code : Array NFA.Node} {entry out : Nat} (ok : s.Pos → Bool)
    (bound : entry < code.size) (ne : out ≠ entry)
    (step : ∀ p seen slots, Valid code seen → entry ∉ seen →
      run code entry p seen slots = if ok p then run code out p (entry :: seen) slots else .fail) :
    Body code out (stayMeaning ok) where
  entry := entry
  region := (· = entry)
  backOutside := ne
  marked := fun _ _ => False
  markedOutside := fun _ h => h
  correct := by
    intro p seen slots m v ready K cont
    cases m with
    | some r => exact ready.elim
    | none =>
      have fresh : entry ∉ seen := fun h => ready _ h rfl
      rw [step p seen slots v fresh]
      by_cases h : ok p = true
      · simp only [stayMeaning, h, ite_true, Tree.bind]
        apply cont ⟨p, [], none⟩ (by simp [stayMeaning, h, Tree.leaves]) _ (valid_cons v fresh bound)
        exact Or.inl ⟨rfl, rfl, by simp, outside_cons rfl⟩
      · simp [stayMeaning, h, Tree.bind]

def readMarked (entry : Nat) (r : ConsumePath) (seen : List Nat) : Prop :=
  r = .here ∧ entry ∉ seen

def readBody {code : Array NFA.Node} {entry out : Nat} (ok : Char → Bool)
    (ne : out ≠ entry)
    (step : ∀ (p : s.Pos) seen slots, entry ∉ seen →
      run code entry p seen slots = if h : p ≠ s.endPos then
        if ok (p.get h) then run code out (p.next h) [] slots else .fail else .fail) :
    Body (s := s) code out (atom ok) where
  entry := entry
  region := (· = entry)
  backOutside := ne
  marked := readMarked entry
  markedOutside := fun he h => ⟨h.1, fun hv => h.2 ((he entry rfl).mpr hv)⟩
  correct := by
    intro p seen slots m _ ready K cont
    have fresh : entry ∉ seen := by
      cases m with
      | none => exact fun h => ready _ h rfl
      | some r => exact ready.2
    rw [step p seen slots fresh]
    by_cases h : p ≠ s.endPos
    · by_cases hc : ok (p.get h) = true
      · simp only [atom, dite_eq_left h, hc, ite_true, Tree.bind]
        apply cont ⟨p.next h, [], some .here⟩ (by simp [atom, h, hc, Tree.leaves]) [] (by simp [Valid])
        exact Or.inr ⟨String.Pos.lt_next (h := h), .here, rfl, by simp [readMarked], by simp [Fresh]⟩
      · simp [atom, h, hc, Tree.bind]
    · simp [atom, h, Tree.bind]

/-- The compiler's empty-language instruction. -/
def Body.empty {code : Array NFA.Node} {entry out : Nat}
    (node : code[entry]? = some .fail) (_bound : entry < code.size) (ne : out ≠ entry) :
    Body (s := s) code out (eval .empty) where
  entry := entry
  region := (· = entry)
  backOutside := ne
  marked := fun _ _ => False
  markedOutside := fun _ h => h
  correct := by
    intro p seen slots m _ _ K _
    simpa [eval, Tree.bind] using run_fail (p := p) (seen := seen) (slots := slots) node

/-- The compiler's epsilon instruction. -/
def Body.epsilon {code : Array NFA.Node} {entry out : Nat}
    (node : code[entry]? = some (.epsilon out)) (bound : entry < code.size) (ne : out ≠ entry) :
    Body (s := s) code out (eval .epsilon) :=
  stayBody (fun _ => true) bound ne (fun _ _ _ v fresh => by simpa using run_eps node v fresh bound)

/-- The compiler's anchor instruction. -/
def Body.anchor {code : Array NFA.Node} {entry out : Nat} {a}
    (node : code[entry]? = some (.anchor a out)) (bound : entry < code.size) (ne : out ≠ entry) :
    Body (s := s) code out (eval (.anchor a)) :=
  stayBody a.test bound ne (fun _ _ _ v fresh => run_anchor node v fresh bound)

/-- The compiler's character instruction. -/
def Body.char {code : Array NFA.Node} {entry out : Nat} {c}
    (node : code[entry]? = some (.char c out)) (_bound : entry < code.size) (ne : out ≠ entry) :
    Body (s := s) code out (eval (.char c)) :=
  readBody (· == c) ne (fun _ _ _ fresh => run_char node fresh)

/-- The compiler's character-class instruction. -/
def Body.classes {code : Array NFA.Node} {entry out : Nat} {cs}
    (node : code[entry]? = some (.sparse cs out)) (_bound : entry < code.size) (ne : out ≠ entry) :
    Body (s := s) code out (eval (.classes cs)) :=
  readBody (fun c => decide (c ∈ cs)) ne (fun _ _ _ fresh => run_sparse node fresh)

def Body.groupRegion {code close f} (body : Body (s := s) code close f) (start : Nat) : Region :=
  fun j => j = start ∨ j = close ∨ body.region j

def Body.groupMarked {code close f} (body : Body (s := s) code close f) (start : Nat)
    (r : ConsumePath) (seen : List Nat) : Prop := start ∉ seen ∧ body.marked r seen ∧ close ∈ seen

/-- Opening and closing saves around a compiled group body. -/
def Body.group {code : Array NFA.Node} {start close out tag : Nat} {e : Expr}
    (body : Body (s := s) code close (eval e))
    (startOutside : ¬ body.region start) (ne : start ≠ close)
    (outOutside : ¬ body.groupRegion start out)
    (nodeStart : code[start]? = some (.save (2*tag) body.entry))
    (nodeClose : code[close]? = some (.save (2*tag+1) out))
    (boundStart : start < code.size) (boundClose : close < code.size) :
    Body (s := s) code out (eval (.group tag e)) where
  entry := start
  region := body.groupRegion start
  backOutside := outOutside
  marked := body.groupMarked start
  markedOutside := by
    intro r u v he h
    exact ⟨fun hv => h.1 ((he start (Or.inl rfl)).mpr hv),
      body.markedOutside (fun j hj => he j (Or.inr (Or.inr hj))) h.2.1,
      (he close (Or.inr (Or.inl rfl))).mp h.2.2⟩
  correct := by
    intro p seen slots m v ready K cont
    have fr : start ∉ seen := by
      cases m with
      | none => exact fun h => ready _ h (Or.inl rfl)
      | some r => exact ready.1
    have childReady : match m with
        | none => Fresh body.region (start :: seen)
        | some r => body.marked r (start :: seen) := by
      cases m with
      | none => exact fresh_cons_outside startOutside (fun j hj hr => ready j hj (Or.inr (Or.inr hr)))
      | some r => exact body.markedOutside (cons_agrees startOutside) ready.2.1
    have closeSeen : close ∈ start :: seen ↔ m.isSome = true := by
      cases m with
      | none =>
        have h : close ∉ seen := fun h => ready _ h (Or.inr (Or.inl rfl))
        simp [Ne.symm ne, h]
      | some r => simp [ready.2.2]
    rw [run_save nodeStart v fr boundStart, eval, bind_assoc]
    apply body.correct _ _ _ _ (valid_cons v fr boundStart) (by cases m <;> exact childReady)
    intro x hx after va post
    let y : Hit s := { x with writes := (2*tag,p) :: x.writes ++ [(2*tag+1,x.stop)] }
    by_cases blocked : x.stop = p ∧ m.isSome
    · rw [ite_eq_left blocked, Tree.bind]
      rcases post with ⟨_,_,_,pres⟩ | ⟨lt,_,_,_,_⟩
      · exact run_seen _ _ _ _ _ ((pres close body.backOutside).mpr (closeSeen.mpr blocked.2))
      · simp [blocked.1, String.Pos.lt_iff, String.Pos.Raw.lt_iff] at lt
    · rw [ite_eq_right blocked, Tree.bind]
      have un : close ∉ after := by
        rcases post with ⟨eq,_,_,pres⟩ | ⟨_,_,_,_,clean⟩
        · exact fun h => blocked ⟨eq, closeSeen.mp ((pres close body.backOutside).mp h)⟩
        · exact fun h => clean close h body.backOutside
      rw [run_save nodeClose va un boundClose, ← replay_append, ← replay_append]
      have hy : y ∈ (eval (.group tag e) p m).leaves := by
        rw [eval]
        apply mem_bind_done hx
        simp [blocked, y, Tree.leaves]
      apply cont y hy _ (valid_cons va un boundClose)
      rcases post with ⟨eq,last,_,pres⟩ | ⟨lt,r,last,md,clean⟩
      · left
        have startMem : start ∈ after := (pres start startOutside).mpr (by simp)
        refine ⟨eq, last, List.mem_cons_of_mem _ startMem, ?_⟩
        intro j hj
        exact ((outside_cons (I := body.groupRegion start) (Or.inr (Or.inl rfl))) j hj).trans
          ((pres j (fun h => hj (Or.inr (Or.inr h)))).trans
            ((outside_cons (I := body.groupRegion start) (Or.inl rfl)) j hj))
      · right
        have startFresh : start ∉ after := fun h => clean start h startOutside
        refine ⟨lt, r, last, ⟨by simp [ne, startFresh], ?_, by simp⟩, ?_⟩
        · exact body.markedOutside (cons_agrees body.backOutside) md
        · intro j hj hn
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hn (Or.inr (Or.inl rfl))
          · exact clean j hj (fun h => hn (Or.inr (Or.inr h)))

def Body.alternateRegion {code out} {f g : Meaning s} (a : Body code out f) (b : Body code out g)
    (entry : Nat) : Region := fun j => j = entry ∨ a.region j ∨ b.region j

def Body.alternateMarked {code out} {f g : Meaning s} (a : Body code out f) (b : Body code out g)
    (entry : Nat) (r : ConsumePath) (seen : List Nat) : Prop :=
  entry ∉ seen ∧ match r with
  | .here => False
  | .left r => a.marked r seen ∧ Fresh b.region seen
  | .right r => Fresh a.region seen ∧ b.marked r seen

private theorem fresh_agrees {I : Region} {u v : List Nat}
    (he : ∀ j, I j → (j ∈ u ↔ j ∈ v)) (h : Fresh I u) : Fresh I v :=
  fun j hj hi => h j ((he j hi).mpr hj) hi

private theorem alternate_branch {code : Array NFA.Node} {out entry : Nat} {f : Meaning s}
    (b : Body code out f) (I : Region) (marked : ConsumePath → List Nat → Prop)
    (tag : ConsumePath → ConsumePath) (entryIn : I entry) (entryOutside : ¬ b.region entry)
    (sub : ∀ j, b.region j → I j)
    (tagged : ∀ r after, b.marked r after → Fresh (fun j => ¬ b.region j) after →
      marked (tag r) after)
    (p : s.Pos) (seen : List Nat) (slots : Slots s) (m : Mark)
    (v : Valid code (entry :: seen))
    (ready : match m with | none => Fresh b.region seen | some r => b.marked r seen)
    (K : Hit s → Tree (s.Pos × Slots s))
    (cont : ∀ x ∈ ((f p m).bind fun x => .done {x with last := x.last.map tag}).leaves,
      ∀ after, Valid code after → Post I entry marked p seen x after →
        run code out x.stop after (replay slots x.writes) = K x) :
    run code b.entry p (entry :: seen) slots =
      (f p m).bind (fun x => K {x with last := x.last.map tag}) := by
  have rd : match m with | none => Fresh b.region (entry :: seen) | some r => b.marked r (entry :: seen) := by
    cases m with
    | none => exact fresh_cons_outside entryOutside ready
    | some r => exact b.markedOutside (cons_agrees entryOutside) ready
  apply b.correct _ _ _ _ v (by cases m <;> exact rd)
  intro x hx after va post
  apply cont {x with last := x.last.map tag} (mem_bind_done hx (by simp [Tree.leaves])) _ va
  rcases post with ⟨eq,last,_,pres⟩ | ⟨lt,r,last,md,clean⟩
  · left
    refine ⟨eq, by simp [last], (pres entry entryOutside).mpr (by simp), ?_⟩
    intro j hj
    exact (pres j (fun h => hj (sub j h))).trans (outside_cons entryIn j hj)
  · right
    exact ⟨lt, tag r, by simp [last], tagged r after md clean,
      fun j hj hn => clean j hj (fun h => hn (sub j h))⟩

/-- A split with the left branch first and both branches exiting to `out`. -/
def Body.alternate {code : Array NFA.Node} {entry out : Nat} {e₁ e₂ : Expr}
    (a : Body (s := s) code out (eval e₁)) (b : Body (s := s) code out (eval e₂))
    (entryA : ¬ a.region entry) (entryB : ¬ b.region entry) (ne : out ≠ entry)
    (disjoint : ∀ j, a.region j → ¬ b.region j)
    (node : code[entry]? = some (.split a.entry b.entry)) (bound : entry < code.size) :
    Body (s := s) code out (eval (.alternate e₁ e₂)) where
  entry := entry
  region := a.alternateRegion b entry
  backOutside := fun h => h.elim ne (fun h => h.elim a.backOutside b.backOutside)
  marked := a.alternateMarked b entry
  markedOutside := by
    intro r u v he h
    have ha j hj := he j (Or.inr (Or.inl hj))
    have hb j hj := he j (Or.inr (Or.inr hj))
    refine ⟨fun hv => h.1 ((he entry (Or.inl rfl)).mpr hv), ?_⟩
    cases r with
    | here => exact h.2
    | left r => exact ⟨a.markedOutside ha h.2.1, fresh_agrees hb h.2.2⟩
    | right r => exact ⟨fresh_agrees ha h.2.1, b.markedOutside hb h.2.2⟩
  correct := by
    intro p seen slots m v ready K cont
    have fr : entry ∉ seen := by
      cases m with
      | none => exact fun h => ready _ h (Or.inl rfl)
      | some r => exact ready.1
    have ra : (fun n : Mark => match n with
        | none => Fresh a.region seen | some r => a.marked r seen) (lhs m) := by
      cases m with
      | none => exact fun j hj hr => ready j hj (Or.inr (Or.inl hr))
      | some r => cases r with
        | here => exact ready.2.elim
        | left r => exact ready.2.1
        | right r => exact ready.2.1
    have rb : (fun n : Mark => match n with
        | none => Fresh b.region seen | some r => b.marked r seen) (rhs m) := by
      cases m with
      | none => exact fun j hj hr => ready j hj (Or.inr (Or.inr hr))
      | some r => cases r with
        | here => exact ready.2.elim
        | left r => exact ready.2.2
        | right r => exact ready.2.2
    have vs := valid_cons v fr bound
    rw [run_split (g := true) (by simpa using node) v fr bound, eval, Tree.bind]
    change Tree.fork _ _ = Tree.fork _ _
    simp only [bind_assoc, Tree.bind]
    congr 1
    · refine alternate_branch a (a.alternateRegion b entry) (a.alternateMarked b entry)
        ConsumePath.left (Or.inl rfl) entryA (fun j hj => Or.inr (Or.inl hj))
        (fun _ _ md clean => ⟨fun h => clean entry h entryA, md,
          fun j hj hb => clean j hj (fun ha => disjoint j ha hb)⟩) p seen slots _ vs ra K ?_
      intro x hx after va post
      apply cont x _ after va post
      rw [eval, Tree.leaves, List.mem_append]
      exact Or.inl hx
    · refine alternate_branch b (a.alternateRegion b entry) (a.alternateMarked b entry)
        ConsumePath.right (Or.inl rfl) entryB (fun j hj => Or.inr (Or.inr hj))
        (fun _ _ md clean => ⟨fun h => clean entry h entryB,
          (fun j hj ha => clean j hj (disjoint j ha)), md⟩) p seen slots _ vs rb K ?_
      intro x hx after va post
      apply cont x _ after va post
      rw [eval, Tree.leaves, List.mem_append]
      exact Or.inr hx

end Regex.Data.Expr.Ordered.Direct