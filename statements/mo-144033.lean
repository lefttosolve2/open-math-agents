import Mathlib

/-!
# Uniform rational approximation of an inverse square root

MathOverflow question 144033 and Robert Israel's compactification approach.
https://mathoverflow.net/questions/144033

For a complex parameter with nonzero imaginary part, the principal inverse
square root of x² − k² is uniformly approximable on the entire real line.
The approximants are explicitly polynomials in 1 / (1 + x²), so they are
rational functions without real poles.
-/

namespace OMA.S_mo_144033

noncomputable def compactCoordinate (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

noncomputable def inverseRoot (k : ℂ) (x : ℝ) : ℂ :=
  (((x : ℂ) ^ (2 : ℕ) - k ^ (2 : ℕ)) ^ (2⁻¹ : ℂ))⁻¹

theorem main : ∀ (k : ℂ), k.im ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∃ p q : Polynomial ℝ, ∀ x : ℝ,
      ‖((p.eval (compactCoordinate x) : ℝ) : ℂ) +
        ((q.eval (compactCoordinate x) : ℝ) : ℂ) * Complex.I - inverseRoot k x‖ ≤ ε := by
  sorry

end OMA.S_mo_144033
