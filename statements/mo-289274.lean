import Mathlib

/-!
# Is the equational theory of the variety of ternary self-distributive algebras decidable?

Source: https://mathoverflow.net/questions/289274
Credit: @SirMacke

A ternary self-distributive algebra is a set `X` with a ternary operation `t` satisfying
`t(u, v, t(x, y, z)) = t(t(u, v, x), t(u, v, y), t(u, v, z))`.
The question asks whether the equational theory of this variety is decidable: is there an
algorithm that, given two terms `s`, `t` in the language of one ternary operation over the
variables `x₀, x₁, …`, decides whether the identity `s = t` holds in every ternary
self-distributive algebra?

Conventions: terms are the inductive type `Term`; to speak about computability they are
encoded in Polish (prefix) notation as lists over `Option ℕ` (`none` is the operation symbol,
`some n` is the variable `xₙ`), an injective and evidently computable encoding. A list pair that
does not encode two terms is not in the set (well-formedness of a list is itself decidable, so
this does not change the decidability question). The source asks a yes/no question; we state
the positive answer (decidable), as the source suggests, in the style of other decidability
statements here.
-/

namespace OMA.S_mo_289274

/-- Terms in one ternary operation symbol over variables indexed by `ℕ`. -/
inductive Term : Type
  | var : ℕ → Term
  | op : Term → Term → Term → Term

/-- Polish (prefix) notation for a term. -/
def Term.toPolish : Term → List (Option ℕ)
  | .var n => [some n]
  | .op a b c => none :: (a.toPolish ++ b.toPolish ++ c.toPolish)

/-- Value of a term in an algebra `(X, t)` under the assignment `v` of the variables. -/
def Term.eval {X : Type} (t : X → X → X → X) (v : ℕ → X) : Term → X
  | .var n => v n
  | .op a b c => t (a.eval t v) (b.eval t v) (c.eval t v)

/-- `(X, t)` is a ternary self-distributive algebra. -/
def IsTernarySelfDistributive {X : Type} (t : X → X → X → X) : Prop :=
  ∀ u v x y z : X, t u v (t x y z) = t (t u v x) (t u v y) (t u v z)

/-- The identity `s = r` holds in every ternary self-distributive algebra. -/
def Holds (s r : Term) : Prop :=
  ∀ (X : Type) (t : X → X → X → X), IsTernarySelfDistributive t →
    ∀ v : ℕ → X, s.eval t v = r.eval t v

/-- The equational theory, as a set of pairs of encoded terms. -/
def EquationalTheory (p : List (Option ℕ) × List (Option ℕ)) : Prop :=
  ∃ s r : Term, s.toPolish = p.1 ∧ r.toPolish = p.2 ∧ Holds s r

theorem main : ComputablePred EquationalTheory := by
  sorry

end OMA.S_mo_289274
