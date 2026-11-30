import Mathlib

/-!
# Integral of the Brownian heat kernel

Ma Elena Hernández-Hernández and Pablo Padilla-Longoria,
*A Probabilistic Approach to the Existence of Solutions to Semilinear Elliptic Equations*,
the heat-kernel identity in Section 2.1 following equation (2.5).
https://arxiv.org/abs/2309.13663

For dimension at least three, integrating the Brownian transition density in time
gives the Newtonian kernel at positive separation r = |x − y|.
The coefficient is the explicit Gamma quotient in the displayed identity.
-/

open Set MeasureTheory

namespace OMA.S_arxiv_2309_13663

theorem main :
    ∀ (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r),
      (∫ t : ℝ in Ioi 0, (1 / (2 * Real.pi * t) ^ ((d : ℝ) / 2)) *
          Real.exp (-(r ^ 2) / (2 * t))) =
        Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
          (1 / r ^ (d - 2)) := by
  sorry

end OMA.S_arxiv_2309_13663
