module

public import Regex.Data.Classes

open Regex.Data (PerlClass)

public section

namespace Regex.Syntax.Parser

inductive Error where
  | unexpectedEof
  | unexpectedChar (c : Char)
  | unexpectedEscapedChar (c : Char)
  | unexpectedPerlClassInRange (cls : PerlClass)
  | invalidRange (c₁ : Char) (c₂ : Char)
  | invalidRepetition (min : Nat) (max : Nat)
  | expectedEof
  | invalidCodePoint (n : Nat)
  | tooManyHexDigits (n : Nat)
  | unsupportedCharacterClass
deriving Repr, Inhabited, DecidableEq

instance : ToString Error where
  toString := fun e =>
    let msg :=
      match e with
      | .unexpectedEof => "unexpected end of input"
      | .unexpectedChar c => s!"unexpected character '{c}'"
      | .unexpectedEscapedChar c => s!"unexpected escaped character '\\{c}'"
      | .unexpectedPerlClassInRange cls => s!"unexpected Perl class in range: {reprStr cls}"
      | .invalidRange c₁ c₂ => s!"invalid range: '{c₁}'-'{c₂}'"
      | .invalidRepetition min max => s!"invalid repetition: {min}..{max}"
      | .expectedEof => "unexpected trailing input"
      | .invalidCodePoint n => s!"invalid code point: {n}"
      | .tooManyHexDigits n => s!"too many hex digits: {n}"
      | .unsupportedCharacterClass => "unsupported character class"
    let hint : Option String :=
      match e with
      | .unexpectedEof =>
        some "the input ends too early: a group or a character class may be missing its closing bracket"
      | .unexpectedChar c =>
        if c = ')' then
          some "there is no open group to close: remove the ')' or add a '(' before it"
        else if c = ']' then
          some "there is no open character class to close: remove the ']' or add a '[' before it"
        else
          none
      | .unexpectedEscapedChar _ =>
        some "valid escapes are: \\n \\t \\r \\a \\f \\v \\0 \\- \\} \\\\ \\d \\D \\s \\S \\w \\W \\xNN \\u{...}"
      | .unexpectedPerlClassInRange _ =>
        some "a Perl class cannot be a range endpoint: use it outside the range, e.g. '\\d' instead of '[\\d-z]'"
      | .invalidRange _ _ =>
        some "the first character of a range must not come after the second one: swap them"
      | .invalidRepetition _ _ =>
        some "the minimum must not be larger than the maximum: write the smaller number first, e.g. 'a{2,4}'"
      | .expectedEof =>
        some "the regular expression ends before the input does: check for a stray character or a missing '|'"
      | .tooManyHexDigits _ =>
        some "a Unicode escape accepts at most 6 hex digits"
      | .unsupportedCharacterClass =>
        some "POSIX classes such as '[:alpha:]' are not supported: use '\\w', '\\d' or an explicit range"
      | .invalidCodePoint _ =>
        some "a code point must be a valid Unicode scalar value"
    match hint with
    | .some s => msg ++ "\n  hint: " ++ s
    | .none => msg

end Regex.Syntax.Parser

end
