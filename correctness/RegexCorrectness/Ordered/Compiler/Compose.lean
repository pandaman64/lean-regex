module

public import RegexCorrectness.Ordered.Compiler.Fragment
import all RegexCorrectness.Ordered.ExprTree.Basic

open Regex.NFA.Semantics.Backtracking
open Regex.Data

@[expose] public section

namespace Regex.Data.Expr.Ordered.Direct

variable {s : String}

def Body.loopRegion {code back f} (b : Body (s := s) code back f) (entry : Nat) : Region :=
  fun j => j = entry ∨ j = back ∨ b.region j

def Body.loopMarked {code back f} (b : Body (s := s) code back f) (entry : Nat)
    (r : ConsumePath) (seen : List Nat) : Prop := entry ∉ seen ∧ back ∈ seen ∧ b.marked r seen

def loopMeaning (f : Meaning s) (req g consuming : Bool) : Meaning s := fun p m =>
  if !req && consuming && m.isSome then .fail else
    let take := (f p m).bind fun x => if x.stop = p ∧ m.isSome then .fail else evalLoopTail g f x
    if req then take else Tree.choice g take (.done ⟨p, [], none⟩)

theorem loop_correct {code : Array NFA.Node} {back out entry : Nat} {f : Meaning s}
    (body : Body code back f) (req g consuming : Bool)
    (entryOutside : ¬ body.region entry) (ne : entry ≠ back)
    (bdE : entry < code.size) (bdR : back < code.size)
    (nodeR : code[back]? = some (if g then .split body.entry out else .split out body.entry))
    (nodeE : code[entry]? = some (if req then .epsilon body.entry else if consuming then .epsilon back
      else if g then .split body.entry out else .split out body.entry))
    (progress : consuming → ∀ p m x, x ∈ (f p m).leaves → p < x.stop)
    (p : s.Pos) (seen : List Nat) (slots : Slots s) (m : Mark) (v : Valid code seen)
    (ready : match m with | none => Fresh (body.loopRegion entry) seen | some r => body.loopMarked entry r seen)
    (K : Hit s → Tree (s.Pos × Slots s))
    (cont : ∀ x, x ∈ (loopMeaning f req g consuming p m).leaves → ∀ after, Valid code after →
      Post (body.loopRegion entry) entry (body.loopMarked entry) p seen x after →
      run code out x.stop after (replay slots x.writes) = K x) :
    run code entry p seen slots = (loopMeaning f req g consuming p m).bind K := by
  let I := body.loopRegion entry
  have eFresh : entry ∉ seen := by
    cases m with
    | none => exact fun h => ready entry h (Or.inl rfl)
    | some r => exact ready.1
  have vE := valid_cons v eFresh bdE
  have outsideE : Outside I seen (entry :: seen) := by
    intro j hj; simp [show j ≠ entry from fun h => hj (Or.inl h)]
  let Q : Hit s → List Nat → Prop := fun x hist =>
    (x.stop = p ∧ x.last = none ∧ entry ∈ hist ∧ Outside I seen hist) ∨
    (p < x.stop ∧ x.last.isSome ∧ Fresh (fun j => ¬ body.region j) hist)
  let P : Hit s → List Nat → Prop := fun x hist => Q x hist ∧
    ∀ z ∈ (evalLoopTail g f x).leaves, z ∈ (loopMeaning f req g consuming p m).leaves
  have exitBack : ∀ x hist, Valid code hist → back ∉ hist → BodyReady body x hist → P x hist →
      run code out x.stop (back :: hist) (replay slots x.writes) = K x := by
    intro x hist vh un rd hP
    apply cont x (hP.2 x (by rw [evalLoopTail]; exact Tree.mem_choice_iff.mpr (Or.inr (by simp [Tree.leaves])))) _ (valid_cons vh un bdR)
    rcases hP.1 with ⟨eq,mark,eh,pres⟩|⟨lt,mark,clean⟩
    · left; refine ⟨eq,mark,List.mem_cons_of_mem _ eh,?_⟩
      intro j hj; simpa [show j ≠ back from fun h => hj (Or.inr (Or.inl h))] using pres j hj
    · right; refine ⟨lt,?_⟩
      cases hm : x.last with
      | none => simp [hm] at mark
      | some r =>
        have md : body.marked r hist := by simpa [BodyReady,hm] using rd
        refine ⟨r,rfl,⟨?_,by simp,?_⟩,?_⟩
        · simp [ne, show entry ∉ hist from fun h => clean _ h entryOutside]
        · apply body.markedOutside _ md
          intro j hj
          simp [show j ≠ back from fun h => body.backOutside (h ▸ hj)]
        · intro j hj hn
          rcases List.mem_cons.mp hj with rfl|hh
          · exact hn (Or.inr (Or.inl rfl))
          · exact clean j hh (fun h => hn (Or.inr (Or.inr h)))
  have grow : ∀ (a b : Hit s) before after r, P a before → a.last = some r →
      b ∈ (f a.stop (some r)).leaves → a.stop < b.stop → b.last.isSome →
      Fresh (fun j => ¬body.region j) after → P {b with writes := a.writes ++ b.writes} after := by
    intro a b before after r ha hm hb lt mark cl
    refine ⟨Or.inr ⟨?_,mark,cl⟩,?_⟩
    · rcases ha.1 with ⟨eq,_,_,_⟩|⟨h,_,_⟩
      · exact eq ▸ lt
      · exact String.Pos.lt_trans h lt
    · intro z hz
      apply ha.2
      rw [evalLoopTail,hm]
      apply Tree.mem_choice_iff.mpr (Or.inl ?_)
      apply Tree.mem_bind_of hb
      rw [dite_eq_left lt]
      exact hz
  have takeMem (hstop : ¬ (!req && consuming && m.isSome) = true) (x : Hit s)
      (hx : x ∈ (f p m).leaves) (allow : ¬ (x.stop = p ∧ m.isSome)) :
      ∀ z ∈ (evalLoopTail g f x).leaves, z ∈ (loopMeaning f req g consuming p m).leaves := by
    intro z hz
    have ht : z ∈ ((f p m).bind fun h => if h.stop = p ∧ m.isSome then .fail else evalLoopTail g f h).leaves := by
      apply Tree.mem_bind_of hx
      simpa [allow] using hz
    unfold loopMeaning
    rw [ite_eq_right hstop]
    cases req
    · exact Tree.mem_choice_iff.mpr (Or.inl ht)
    · exact ht
  have startBody (hist : List Nat) (vh : Valid code hist)
      (allowEntry : ¬ (!req && consuming && m.isSome) = true)
      (histE : entry ∈ hist) (histO : Outside I seen hist)
      (histR : back ∈ hist ↔ (consuming = true ∧ !req = true) ∨ m.isSome = true)
      (rd : match m with | none => Fresh body.region hist | some r => body.marked r hist) :
      run code body.entry p hist slots =
        (f p m).bind (fun x => if x.stop = p ∧ m.isSome then .fail else (evalLoopTail g f x).bind K) := by
    apply body.correct _ _ _ _ vh (by cases m <;> exact rd)
    intro x hx after va post
    rcases post with ⟨eq,mark,be,pres⟩|⟨lt,r,mark,md,clean⟩
    · by_cases hm : m.isSome = true
      · have hr : back ∈ after := (pres back body.backOutside).mpr (histR.mpr (Or.inr hm))
        simp [eq, hm, run_seen _ _ _ _ _ hr]
      · have nc : consuming = false := by
          cases hc : consuming
          · rfl
          · have h := progress hc p m x hx
            simp [eq, String.Pos.lt_iff, String.Pos.Raw.lt_iff] at h
        have un : back ∉ after := fun h => by
          have := histR.mp ((pres back body.backOutside).mp h)
          simp [nc,hm] at this
        have rd' : BodyReady body x after := by simpa [BodyReady,mark] using be
        have px : P x after := ⟨Or.inl ⟨eq,mark,(pres entry entryOutside).mpr histE,
          fun j hj => (pres j (fun h => hj (Or.inr (Or.inr h)))).trans (histO j hj)⟩,
          takeMem allowEntry x hx (by simp [hm])⟩
        simpa [eq, hm] using back_correct body g nodeR bdR slots x after va un rd' P px grow K exitBack
    · have un : back ∉ after := fun h => clean _ h body.backOutside
      have rd' : BodyReady body x after := by simpa [BodyReady,mark] using md
      have neP : x.stop ≠ p := by intro h; simp [h,String.Pos.lt_iff,String.Pos.Raw.lt_iff] at lt
      simpa [neP] using back_correct body g nodeR bdR slots x after va un rd' P (⟨Or.inr ⟨lt,by simp [mark],clean⟩, takeMem allowEntry x hx (by simp [neP])⟩) grow K exitBack
  have rSeen : back ∈ seen ↔ m.isSome = true := by
    cases m with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, iff_false]; exact fun h => ready back h (Or.inr (Or.inl rfl))
    | some r => simp [ready.2.1]
  have rdE : match m with | none => Fresh body.region (entry :: seen) | some r => body.marked r (entry :: seen) := by
    cases m with
    | none =>
      intro j h hj
      rcases List.mem_cons.mp h with rfl|h
      · exact entryOutside hj
      · exact ready j h (Or.inr (Or.inr hj))
    | some r =>
      apply body.markedOutside _ ready.2.2
      intro j hj; simp [show j ≠ entry from fun h => entryOutside (h ▸ hj)]
  have bindIf (x : Hit s) : ((if x.stop = p ∧ m.isSome then Tree.fail else evalLoopTail g f x).bind K) =
      (if x.stop = p ∧ m.isSome then Tree.fail else (evalLoopTail g f x).bind K) := by split <;> rfl
  unfold loopMeaning
  cases req
  case true =>
    have hR : back ∈ entry :: seen ↔ (consuming = true ∧ !true = true) ∨ m.isSome = true := by
      simpa [Ne.symm ne] using rSeen
    rw [run_eps (by simpa using nodeE) v eFresh bdE]
    simpa [Tree.bind_assoc, Tree.bind, bindIf] using startBody _ vE (by simp) (by simp) outsideE hR (by cases m <;> exact rdE)
  case false =>
    cases consuming
    case false =>
      have hR : back ∈ entry :: seen ↔ (false = true ∧ !false = true) ∨ m.isSome = true := by
        simpa [Ne.symm ne] using rSeen
      have sk := cont ⟨p, [], none⟩ (by unfold loopMeaning; simp; exact Tree.mem_choice_iff.mpr (Or.inr (by simp [Tree.leaves]))) (entry :: seen) vE (Or.inl ⟨rfl,rfl,by simp,outsideE⟩)
      rw [run_split (l := body.entry) (r := out) (g := g) (by simpa using nodeE) v eFresh bdE]
      rw [startBody _ vE (by simp) (by simp) outsideE hR (by cases m <;> exact rdE)]
      simpa [Tree.bind_choice, Tree.bind_assoc, Tree.bind, bindIf, replay] using
        congrArg (Tree.choice g ((f p m).bind fun x => if x.stop = p ∧ m.isSome then .fail else (evalLoopTail g f x).bind K)) sk
    case true =>
      rw [run_eps (by simpa using nodeE) v eFresh bdE]
      cases m with
      | some r =>
        have hh : back ∈ entry :: seen := List.mem_cons_of_mem _ ready.2.1
        simp [run_seen _ _ _ _ _ hh,Tree.bind]
      | none =>
        have un : back ∉ entry :: seen := by simpa [Ne.symm ne] using (show back ∉ seen from fun h => ready back h (Or.inr (Or.inl rfl)))
        have vR := valid_cons vE un bdR
        have oR : Outside I seen (back :: entry :: seen) := by
          intro j hj
          simpa [show j ≠ back from fun h => hj (Or.inr (Or.inl h))] using outsideE j hj
        have rdR : Fresh body.region (back :: entry :: seen) := by
          intro j h hj
          rcases List.mem_cons.mp h with rfl | h
          · exact body.backOutside hj
          · exact rdE j h hj
        have hR : back ∈ back :: entry :: seen ↔ (true = true ∧ !false = true) ∨ (none : Mark).isSome = true := by simp
        have sk := cont ⟨p, [], none⟩ (by unfold loopMeaning; simp; exact Tree.mem_choice_iff.mpr (Or.inr (by simp [Tree.leaves]))) (back :: entry :: seen) vR (Or.inl ⟨rfl,rfl,by simp,oR⟩)
        rw [run_split nodeR vE un bdR, startBody _ vR (by simp) (by simp) oR hR rdR]
        simpa [Tree.bind_choice,Tree.bind_assoc,Tree.bind,replay] using
          congrArg (Tree.choice g ((f p none).bind fun x => (evalLoopTail g f x).bind K)) sk


def Body.ready {code back f} (b : Body (s := s) code back f) (m : Mark) (hist : List Nat) : Prop :=
  match m with | none => Fresh b.region hist | some r => b.marked r hist

def catHit (x y : Hit s) : Hit s :=
  ⟨y.stop, x.writes ++ y.writes, y.last.map .right <|> x.last.map .left⟩

def catMeaning (f g : Meaning s) : Meaning s := fun p m =>
  (f p (lhs m)).bind fun x =>
    if x.stop = p ∧ (lhs m).isSome then .fail else
      (g x.stop (if x.stop = p then rhs m else none)).bind fun y => .done (catHit x y)

def catMarked {code out} {f g : Meaning s} {b : Body (s := s) code out g} (a : Body code b.entry f)
    (r : ConsumePath) (hist : List Nat) : Prop :=
  match r with
  | .here => False
  | .left k => a.marked k hist ∧ b.entry ∈ hist
  | .right k => Fresh a.region hist ∧ b.marked k hist

theorem fresh_congr {I : Region} {a b : List Nat} (eq : ∀ j, I j → (j ∈ a ↔ j ∈ b))
    (h : Fresh I a) : Fresh I b := fun j jb hj => h j ((eq j hj).mpr jb) hj

theorem cat_correct {code : Array NFA.Node} {out : Nat} {f g : Meaning s}
    (b : Body code out g) (a : Body code b.entry f)
    (dj : ∀ j, a.region j → ¬ b.region j) (ea : a.region a.entry)
    (p : s.Pos) (seen : List Nat) (slots : Slots s) (m : Mark) (v : Valid code seen)
    (rd : match m with | none => Fresh (fun j => a.region j ∨ b.region j) seen
                       | some r => catMarked a r seen)
    (K : Hit s → Tree (s.Pos × Slots s))
    (cont : ∀ x, x ∈ (catMeaning f g p m).leaves → ∀ hist, Valid code hist →
      Post (fun j => a.region j ∨ b.region j) a.entry (catMarked a) p seen x hist →
      run code out x.stop hist (replay slots x.writes) = K x) :
    run code a.entry p seen slots = (catMeaning f g p m).bind K := by
  have ra : a.ready (lhs m) seen := by
    cases m with
    | none => exact fun j h hj => rd j h (Or.inl hj)
    | some r => cases r with
      | here => exact rd.elim
      | left r => exact rd.1
      | right r => exact rd.1
  have rb (h : (lhs m).isSome = false) : b.ready (rhs m) seen := by
    cases m with
    | none => exact fun j h hj => rd j h (Or.inr hj)
    | some r => cases r with
      | here => exact rd.elim
      | left r => simp [lhs] at h
      | right r => exact rd.2
  have rbBlock (h : (lhs m).isSome = true) : b.entry ∈ seen := by
    cases m with
    | none => simp [lhs] at h
    | some r => cases r with
      | here => exact rd.elim
      | left r => exact rd.2
      | right r => simp [lhs] at h
  unfold catMeaning
  rw [Tree.bind_assoc]
  apply a.correct _ _ _ _ v ra
  intro x hx hist vh postA
  let mB := if x.stop = p then rhs m else none
  by_cases blocked : x.stop = p ∧ (lhs m).isSome
  · rcases postA with ⟨_,_,_,pres⟩|⟨lt,_,_,_,_⟩
    · rw [run_seen _ _ _ _ _ ((pres _ a.backOutside).mpr (rbBlock blocked.2)), ite_eq_left blocked,Tree.bind]
    · have h := blocked.1
      simp [h,String.Pos.lt_iff,String.Pos.Raw.lt_iff] at lt
  · rw [ite_eq_right blocked,Tree.bind_assoc]
    have rB : b.ready mB hist := by
      rcases postA with ⟨eq,_,_,pres⟩|⟨lt,_,_,_,cl⟩
      · have q : (lhs m).isSome = false := by simpa [eq] using blocked
        simp only [mB,eq,ite_true]
        have r := rb q
        have he : ∀ j, b.region j → (j ∈ seen ↔ j ∈ hist) := fun j hj =>
          (pres j (fun ha => dj j ha hj)).symm
        cases heq : rhs m with
        | none => exact fresh_congr he (by simpa [heq,Body.ready] using r)
        | some k => exact b.markedOutside he (by simpa [heq,Body.ready] using r)
      · have neq : x.stop ≠ p := by intro h; simp [h,String.Pos.lt_iff,String.Pos.Raw.lt_iff] at lt
        simp only [mB,neq,ite_false]
        exact fun j hj hb => cl j hj (fun ha => dj j ha hb)
    apply b.correct _ _ _ mB vh rB
    intro y hy after va postB
    rw [← replay_append]
    have hmem : catHit x y ∈ (catMeaning f g p m).leaves := by
      unfold catMeaning
      apply Tree.mem_bind_of hx
      rw [ite_eq_right blocked]
      apply Tree.mem_bind_of hy
      simp [Tree.leaves]
    apply cont (catHit x y) hmem _ va
    rcases postB with ⟨eqB,markB,blockB,presB⟩|⟨ltB,rB,markB,mdB,clB⟩
    · rcases postA with ⟨eqA,markA,blockA,presA⟩|⟨ltA,rA,markA,mdA,clA⟩
      · left
        refine ⟨eqB.trans eqA,by simp [catHit,markA,markB],(presB _ ?_).mpr blockA,?_⟩
        · exact dj _ ea
        · intro j hj
          exact (presB j (fun h => hj (Or.inr h))).trans (presA j (fun h => hj (Or.inl h)))
      · right
        refine ⟨eqB.symm ▸ ltA,.left rA,by simp [catHit,markA,markB],⟨?_,blockB⟩,?_⟩
        · exact a.markedOutside (fun j hj => (presB j (dj j hj)).symm) mdA
        · intro j hh hn
          exact clA j ((presB j (fun h => hn (Or.inr h))).mp hh) (fun h => hn (Or.inl h))
    · right
      refine ⟨?_,.right rB,by simp [catHit,markB],⟨?_,mdB⟩,?_⟩
      · rcases postA with ⟨eq,_,_,_⟩|⟨lt,_,_,_,_⟩
        · exact eq ▸ ltB
        · exact String.Pos.lt_trans lt ltB
      · exact fun j h ha => clB j h (dj j ha)
      · exact fun j h hn => clB j h (fun hb => hn (Or.inr hb))


end Regex.Data.Expr.Ordered.Direct