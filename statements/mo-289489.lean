import Mathlib

/-!
# Polynomial--logarithmic systems on the open standard simplex

Source: https://mathoverflow.net/questions/289489 (myrix, 29 December 2017).
Formalization credit: @momiji555 (Codex, gpt-6.1-sol).

This file states the final, quantitative subquestion of the post: when the
system is zero-dimensional, can its number of real solutions be bounded by
an analogue of Bezout's theorem? The preceding requests for analytic or
numerical methods and a suitable Groebner-basis ring are not propositions
asserted here.

The bound is uniform over all real coefficients, with the number of variables
and a common upper bound on total degrees fixed. No explicit bound, algorithm,
uniqueness, or nondegeneracy of the Jacobian is assumed. Zero-dimensional means
that every solution is isolated inside the open simplex; multiple roots are
allowed and distinct solution points are counted once. Positivity on this
simplex makes each logarithm's argument strictly positive. A finite set in the
conclusion records all solutions, so an infinite set cannot pass through the
zero convention of a finite-cardinality function.
-/

open scoped BigOperators

namespace OMA.S_mo_289489

/-- The interior of the standard real n-simplex. -/
def InSimplex (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∑ i, x i) < 1

/-- The equations in the source, with arbitrary real polynomial coefficients. -/
def IsSolution (n : ℕ) (P : Fin n → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Prop :=
  InSimplex n x ∧
    ∀ i, Real.log (x i / (1 - ∑ j, x j)) + MvPolynomial.eval x (P i) = 0

/-- Every solution is isolated; the radius may depend on that solution. -/
def ZeroDimensional (n : ℕ) (P : Fin n → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x, IsSolution n P x → ∃ r : ℝ, 0 < r ∧
    ∀ y, IsSolution n P y → dist y x < r → y = x

/-- A coefficient-independent bound on the number of solutions in the
zero-dimensional case, as a function of n and the polynomial degree bound. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ d : ℕ, ∃ B : ℕ,
      ∀ P : Fin n → MvPolynomial (Fin n) ℝ,
        (∀ i, (P i).totalDegree ≤ d) → ZeroDimensional n P →
        ∃ S : Finset (Fin n → ℝ),
          (∀ x, x ∈ S ↔ IsSolution n P x) ∧ S.card ≤ B := by
  sorry

end OMA.S_mo_289489