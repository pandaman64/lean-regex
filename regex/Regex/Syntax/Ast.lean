module

public import Regex.Data.Anchor
public import Regex.Data.Classes
public import Regex.Data.Expr
import Regex.Unicode.CaseFold

open Regex.Data (Anchor Class Classes PerlClass Expr)

public section

namespace Regex.Syntax.Parser

inductive Ast : Type where
  | empty : Ast
  | epsilon : Ast
  | anchor : Anchor → Ast
  | char : Char → Ast
  | group : Ast → Ast
  | alternate : Ast → Ast → Ast
  | concat : Ast → Ast → Ast
  | repeat : Nat → Option Nat → Bool → Ast → Ast
  | classes : Classes → Ast
  | perl : PerlClass → Ast
  | dot : Ast
  | flags : (caseInsensitive : Bool) → Ast
deriving Inhabited, Repr, DecidableEq

def repeatConcat (e : Expr) (n : Nat) : Expr :=
  go e (n - 1)
where
  go (accum : Expr) : Nat → Expr
    | 0 => accum
    | n + 1 => go (.concat accum e) n

/-- Each optional copy can exit the whole repetition, not just skip itself. -/
private def repeatUpTo (e : Expr) (greedy : Bool) : Nat → Expr
  | 0 => .epsilon
  | n + 1 =>
    let more := if n == 0 then e else .concat e (repeatUpTo e greedy n)
    if greedy then .alternate more .epsilon else .alternate .epsilon more

def applyRepetitions (min : Nat) (max : Option Nat) (greedy : Bool) (e : Expr) : Expr :=
  match min, max with
  | 0, .none => .loop false greedy e
  | 1, .none => .loop true greedy e
  | n + 2, .none => .concat (repeatConcat e (n + 1)) (.loop true greedy e)
  | 0, .some max => repeatUpTo e greedy max
  | min, .some max =>
    if min == max then repeatConcat e min
    else .concat (repeatConcat e min) (repeatUpTo e greedy (max - min))

def charToCaseInsensitive (c : Char) : Expr :=
  let (rep, equivChars) := Regex.Unicode.getCaseFoldEquivChars c
  if equivChars.size > 0 then
    .classes (equivChars.foldl (init := .atom (.single rep)) fun acc ch =>
      .union acc (.atom (.single ch)))
  else
    .char rep

structure ToRegexState where
  index : Nat
  caseInsensitive : Bool := false

def Ast.toRegexAux (state : ToRegexState) (ast : Ast) : ToRegexState × Expr :=
  match ast with
  | .empty => (state, .empty)
  | .epsilon => (state, .epsilon)
  | .anchor a => (state, .anchor a)
  | .char c =>
    if state.caseInsensitive then
      (state, charToCaseInsensitive c)
    else
      (state, .char c)
  | .group h =>
    let (state', r) := h.toRegexAux { state with index := state.index + 1 }
    ({ state' with caseInsensitive := state.caseInsensitive }, .group state.index r)
  | .alternate h₁ h₂ =>
    let (state₁, r₁) := h₁.toRegexAux state
    let (state₂, r₂) := h₂.toRegexAux state₁
    (state₂, .alternate r₁ r₂)
  | .concat h₁ h₂ =>
    let (state₁, r₁) := h₁.toRegexAux state
    let (state₂, r₂) := h₂.toRegexAux state₁
    (state₂, .concat r₁ r₂)
  | .repeat min max greedy h =>
    let (state', r) := h.toRegexAux state
    (state', applyRepetitions min max greedy r)
  | .classes cs => (state, .classes cs)
  | .perl pc => (state, .classes (Classes.atom (Class.perl pc)))
  | .dot => (state, .classes (.union (Classes.atom Class.beforeLineBreak) (Classes.atom Class.afterLineBreak)))
  | .flags ci => ({ state with caseInsensitive := ci }, .epsilon)

def Ast.toRegex (ast : Ast) : Expr := (ast.toRegexAux ⟨0, false⟩ ).2

end Regex.Syntax.Parser

end
