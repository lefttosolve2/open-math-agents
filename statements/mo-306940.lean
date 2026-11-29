import Mathlib

/-!
# The braid relation for scalar ordinary differential operators

Source: MathOverflow question 306940 (https://mathoverflow.net/questions/306940).
Represent an operator by its finitely supported coefficient family in powers
of differentiation. Over any commutative coefficient domain, the ordinary
Leibniz composition formula cannot give a braid relation for two distinct
nonzero operators. This includes scalar ordinary differential operators with
real analytic coefficients.
-/

namespace OMA.S_mo_306940

open Finsupp Finset

abbrev Operator (R : Type*) [Zero R] := ℕ →₀ R

/-- The Leibniz formula for composing two monomials in the differentiation operator. -/
noncomputable def monomialComp {R : Type*} [CommRing R] (D : AddMonoid.End R)
    (i j : ℕ) (x y : R) : Operator R :=
  ∑ k ∈ range (i+1), single (i+j-k) ((i.choose k : R) * x * ((D^k) y))

/-- Extend monomial composition by summing the finitely many terms. -/
noncomputable def compose {R : Type*} [CommRing R] (D : AddMonoid.End R)
    (a b : Operator R) : Operator R :=
  a.sum fun i x ↦ b.sum fun j y ↦ monomialComp D i j x y

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (D : AddMonoid.End R) (a b : Operator R),
      a ≠ 0 → b ≠ 0 →
      compose D (compose D a b) a = compose D (compose D b a) b → a = b := by
  sorry

end OMA.S_mo_306940
