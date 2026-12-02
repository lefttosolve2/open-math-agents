import Mathlib

/-!
# Density of values of polynomials in two variables

Source: https://mathoverflow.net/questions/45511/density-of-values-of-polynomials-in-two-variables
Asked by Richard Stanley (2010), tagged open-problems.

Let `f(x,y) ∈ ℚ[x,y]` be such that `f(ℤ × ℤ)` is a subset of `ℕ`, and let `g(n)` be the number of
elements of `f(ℤ × ℤ) ∩ {0, 1, ..., n}`. The question is whether `g(n) = O(n / sqrt(log n))`
always holds.

Credit: @pcwhy
-/

namespace OMA.S_mo_45511

open Asymptotics Filter

/-- The set of nonnegative integers attained by `f` at integer points. -/
def valueSet (f : MvPolynomial (Fin 2) ℚ) : Set ℕ :=
  {m | ∃ x y : ℤ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] f = (m : ℚ)}

/-- `g f n` is the number of elements of `f(ℤ × ℤ)` that lie in `{0, 1, ..., n}`. -/
noncomputable def g (f : MvPolynomial (Fin 2) ℚ) (n : ℕ) : ℕ :=
  (valueSet f ∩ Set.Icc 0 n).ncard

/-- Stanley's question: for every `f ∈ ℚ[x,y]` whose values at integer points are nonnegative
integers, the counting function `g` grows at most like `n / sqrt(log n)`. -/
theorem main :
    ∀ f : MvPolynomial (Fin 2) ℚ,
      (∀ x y : ℤ, ∃ m : ℕ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] f = (m : ℚ)) →
      (fun n : ℕ => (g f n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  sorry

end OMA.S_mo_45511
