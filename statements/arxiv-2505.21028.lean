import Mathlib

/-!
# The octic equation of a Cayley oval

Thierry Dana-Picard and Daniel Tsirkin, *Exploration of offsets of Cayley ovals
and their singularities*, Section 2, derivation of Equation (4) from Equation (2).
https://arxiv.org/abs/2505.21028

A point whose distances to the foci have harmonic mean b satisfies the
displayed octic equation. Squaring can introduce additional points, so the
paper derives the polynomial equation as a necessary condition.
-/

namespace OMA.S_arxiv_2505_21028

def octic (a b x y : ℝ) : ℝ :=
  16*a^8 - 16*a^6*b^2 - 64*a^6*x^2 + 64*a^6*y^2 + 16*a^4*b^2*x^2 -
    48*a^4*b^2*y^2 + 96*a^4*x^4 - 64*a^4*x^2*y^2 + 96*a^4*y^4 +
    16*a^2*b^4*x^2 + 16*a^2*b^2*x^4 - 32*a^2*b^2*x^2*y^2 -
    48*a^2*b^2*y^4 - 64*a^2*x^6 - 64*a^2*x^4*y^2 + 64*a^2*x^2*y^4 +
    64*a^2*y^6 - 16*b^2*x^6 - 48*b^2*x^4*y^2 - 48*b^2*x^2*y^4 -
    16*b^2*y^6 + 16*x^8 + 64*x^6*y^2 + 96*x^4*y^4 + 64*x^2*y^6 + 16*y^8

theorem main : ∀ (a b x y : ℝ), 0 < b →
    0 < (x + a)^2 + y^2 → 0 < (x - a)^2 + y^2 →
    (1 / Real.sqrt ((x + a)^2 + y^2) + 1 / Real.sqrt ((x - a)^2 + y^2) = 2 / b) →
    octic a b x y = 0 := by
  sorry

end OMA.S_arxiv_2505_21028
