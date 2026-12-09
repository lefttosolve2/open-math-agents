import Mathlib

/-!
# Transcendence measure
Source: https://mathoverflow.net/questions/436469

The asker asks whether upper bounds for the values and coefficients of a sequence of
integer polynomials in each degree determine a transcendence measure. In the usual
lower-bound sense no such measure is forced, even at degree one and with the upper-bound
constants fixed. For every proposed positive function of coefficient height there is a
number satisfying every approximation hypothesis for which that proposed lower bound
fails in degree one at arbitrarily large heights.

The approximation parameter n ranges over positive integers, as in the displayed bounds.
The polynomials have exactly the specified degree and their coefficients include the
constant and leading coefficients. The two integer coefficients in the last clause
encode a general linear polynomial and their maximum absolute value is its height.
A comment remarks without proof that the information is "obviously not enough to find
a transcendence measure", then discusses upper estimates obtained by powers; the comments
do not give this obstruction to a lower bound. In fact every transcendental real in (1,2)
satisfies the hypotheses (by pigeonhole), so they carry no information beyond transcendence. A measure for a particular number using additional information is
outside the statement.
-/

namespace OMA.S_mo_436469

theorem main :
    ∀ bound : ℕ → ℝ, (∀ h, 0 < bound h) →
      ∃ a : ℂ,
        (∀ k : ℕ, 1 < k → ∀ n : ℕ, 0 < n →
          ∃ P : Polynomial ℤ, P.natDegree = k ∧
            0 < ‖P.eval₂ (Int.castRingHom ℂ) a‖ ∧
            ‖P.eval₂ (Int.castRingHom ℂ) a‖ ≤ (2 * ‖a‖) ^ (n * k) / (n : ℝ) ^ (k * n) ∧
            ∀ l ≤ k, (P.coeff l).natAbs ≤ 4 ^ (n * k) * n ^ n) ∧
        (∀ H : ℕ, ∃ b c : ℤ, c ≠ 0 ∧ H < max b.natAbs c.natAbs ∧
          0 < ‖(b : ℂ) + (c : ℂ) * a‖ ∧
          ‖(b : ℂ) + (c : ℂ) * a‖ < bound (max b.natAbs c.natAbs)) := by
  sorry

end OMA.S_mo_436469
