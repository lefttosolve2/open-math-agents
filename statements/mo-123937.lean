import Mathlib

/-!
# Is any CFL  intersection,union of CFLs that are not inherently ambiguous?

Source: https://mathoverflow.net/questions/123937
Credit: @SirMacke

The question (title only, plus a comment by the asker clarifying "inherently ambiguous" as
"there is no unambiguous grammar that generates the language") asks whether every context-free
language is an intersection or a union of context-free languages that are not inherently
ambiguous, i.e. of unambiguous context-free languages.

Reading chosen (the standard one):
* "CFL" is a context-free language over a finite alphabet (Mathlib's `Language.IsContextFree`).
* A grammar is unambiguous when no word has two different leftmost derivations; a leftmost
  derivation is determined by the list of rules it applies, so we compare those lists.
* "intersection, union of CFLs" means a finite intersection or a finite union (countable unions
  or intersections would make the question trivial, since singletons and their complements are
  regular, hence unambiguous context-free).
* "any" is read as "every": for each CFL `L`, `L` is a finite intersection of unambiguous CFLs
  or a finite union of unambiguous CFLs.
-/

namespace OMA.S_mo_123937

/-- One leftmost rewriting step with rule `r`: the first nonterminal of the string is `r.input`
and it is replaced by `r.output`. -/
inductive LeftmostRewrites {T N : Type} (r : ContextFreeRule T N) :
    List (Symbol T N) → List (Symbol T N) → Prop
  | mk (w : List T) (s : List (Symbol T N)) :
      LeftmostRewrites r (w.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ s)
        (w.map Symbol.terminal ++ r.output ++ s)

/-- `LeftDerivesBy g rs u v`: `v` is obtained from `u` by a leftmost derivation in `g`
applying the rules of the list `rs`, in order. -/
def LeftDerivesBy {T : Type} (g : ContextFreeGrammar T) :
    List (ContextFreeRule T g.NT) → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | [], u, v => u = v
  | r :: rs, u, v => r ∈ g.rules ∧ ∃ m, LeftmostRewrites r u m ∧ LeftDerivesBy g rs m v

/-- A grammar is unambiguous when every word has at most one leftmost derivation
from the initial nonterminal. -/
def Unambiguous {T : Type} (g : ContextFreeGrammar T) : Prop :=
  ∀ (w : List T) (rs₁ rs₂ : List (ContextFreeRule T g.NT)),
    LeftDerivesBy g rs₁ [Symbol.nonterminal g.initial] (w.map Symbol.terminal) →
    LeftDerivesBy g rs₂ [Symbol.nonterminal g.initial] (w.map Symbol.terminal) →
    rs₁ = rs₂

/-- A language is an unambiguous context-free language (i.e. context-free and not inherently
ambiguous) when some unambiguous context-free grammar generates it. -/
def IsUnambiguousCF {T : Type} (L : Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, g.language = L ∧ Unambiguous g

theorem main : ∀ (T : Type) [Fintype T] (L : Language T), L.IsContextFree →
    (∃ (n : ℕ) (Ls : Fin n → Language T), (∀ i, IsUnambiguousCF (Ls i)) ∧
      L = {w | ∀ i, w ∈ Ls i}) ∨
    (∃ (n : ℕ) (Ls : Fin n → Language T), (∀ i, IsUnambiguousCF (Ls i)) ∧
      L = {w | ∃ i, w ∈ Ls i}) := by
  sorry

end OMA.S_mo_123937
