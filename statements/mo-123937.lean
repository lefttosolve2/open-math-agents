import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.List.Chain

/-!
# Decomposing context-free languages into unambiguous ones

Source: https://mathoverflow.net/questions/123937
Credit: @Grippaund23

The question is read as two binary decomposition claims, one for intersection and
one for union. The two decompositions may use different pairs of languages.
Uniqueness of leftmost derivations expresses unambiguity of a grammar.
-/

namespace OMA.S_mo_123937

open ContextFreeGrammar

variable {T : Type}

/-- Apply a production at the first nonterminal, after a prefix of terminals. -/
def LeftmostStep (g : ContextFreeGrammar T) (u v : List (Symbol T g.NT)) : Prop :=
  ∃ r ∈ g.rules, ∃ (terminals : List T) (suffix : List (Symbol T g.NT)),
    u = terminals.map Symbol.terminal ++ (Symbol.nonterminal r.input :: suffix) ∧
    v = terminals.map Symbol.terminal ++ r.output ++ suffix

/-- A leftmost derivation is recorded as its full sequence of sentential forms. -/
def IsLeftmostDerivation (g : ContextFreeGrammar T) (w : List T)
    (forms : List (List (Symbol T g.NT))) : Prop :=
  forms.head? = some [Symbol.nonterminal g.initial] ∧
    forms.getLast? = some (w.map Symbol.terminal) ∧
    forms.IsChain (LeftmostStep g)

def IsUnambiguous (L : Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, g.language = L ∧
    ∀ w (ds es : List (List (Symbol T g.NT))),
      IsLeftmostDerivation g w ds → IsLeftmostDerivation g w es → ds = es

theorem main : ∀ (T : Type) [Finite T] (L : Language T), L.IsContextFree →
    (∃ A B : Language T, IsUnambiguous A ∧ IsUnambiguous B ∧ A ⊓ B = L) ∧
    (∃ A B : Language T, IsUnambiguous A ∧ IsUnambiguous B ∧ A ⊔ B = L) := by
  sorry

end OMA.S_mo_123937
