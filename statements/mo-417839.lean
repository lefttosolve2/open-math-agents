import Mathlib

/-!
# Noncommutative Banach algebras that are local rings

Source: https://mathoverflow.net/questions/417839

Question (MathOverflow 417839, 2022). For a ring `R` let `R⁻¹` be its set of invertible elements
and `rad R` its Jacobson radical. There are noncommutative rings with `R = R⁻¹ ∪ rad R` (Lam, *A
first course in noncommutative rings*, chapter 7). Are there examples of noncommutative Banach
algebras `A` such that `A = A⁻¹ ∪ rad A`?

`main` answers yes, with a complex Banach algebra.

Conventions:
* A Banach algebra is a complete normed `ℂ`-algebra: `NormedRing A`, `NormedAlgebra ℂ A` and
  `CompleteSpace A`.
* `rad A` is the Jacobson radical `(⊥ : Ideal A).jacobson`, the intersection of the maximal left
  ideals of `A`; `A⁻¹` is the set of `a` with `IsUnit a`.
-/

namespace OMA.S_mo_417839

/-- There is a noncommutative complex Banach algebra in which every element is invertible or lies
in the Jacobson radical. -/
theorem main :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℂ A) (_ : CompleteSpace A),
      (∃ a b : A, a * b ≠ b * a) ∧ ∀ a : A, IsUnit a ∨ a ∈ (⊥ : Ideal A).jacobson := by
  sorry

end OMA.S_mo_417839
