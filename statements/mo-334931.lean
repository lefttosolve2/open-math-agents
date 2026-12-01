import Mathlib

namespace OMA.S_mo_334931

/-- The converse and composition laws for the relation algebra in the question.
Multiplication is relational composition, with the identity relation as its unit. -/
def IsRelationAlgebra {R : Type*} [BooleanAlgebra R] [Monoid R] (converse : R → R) : Prop :=
  Function.Involutive converse ∧
  (∀ p q : R, converse (p * q) = converse q * converse p) ∧
  (∀ p q : R, converse (p ⊔ q) = converse p ⊔ converse q) ∧
  (∀ p q r : R, (p ⊔ q) * r = p * r ⊔ q * r) ∧
  (∀ p q : R, converse p * (p * q)ᶜ ≤ qᶜ)

/-- A set generates the algebra if every subalgebra containing it is the whole algebra. -/
def Generates {R : Type*} [BooleanAlgebra R] [Monoid R]
    (converse : R → R) (s : Set R) : Prop :=
  ∀ t : Set R, s ⊆ t → (1 : R) ∈ t →
    (∀ p ∈ t, pᶜ ∈ t) →
    (∀ p ∈ t, converse p ∈ t) →
    (∀ p ∈ t, ∀ q ∈ t, p ⊔ q ∈ t) →
    (∀ p ∈ t, ∀ q ∈ t, p * q ∈ t) →
    t = Set.univ

/-- MathOverflow 334931. Can an infinite, finitely generated relation algebra
have only finitely many powers of each of its elements? -/
theorem main :
    ∃ (R : Type) (_ : BooleanAlgebra R) (_ : Monoid R) (converse : R → R),
      Infinite R ∧ IsRelationAlgebra converse ∧
      (∀ p : R, (Set.range fun k : ℕ => p ^ k).Finite) ∧
      ∃ s : Set R, s.Finite ∧ Generates converse s := by
  sorry

end OMA.S_mo_334931
