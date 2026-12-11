import Mathlib

/-!
# Convergence radius of the holomorphic mirror period

Michel van Garrel, Helge Ruddat and Bernd Siebert,
*Intrinsic enumerative mirror symmetry: Takahashi's log mirror symmetry for (P²,E) revisited*,
Section 2.2, the convergence-radius claim following equation (2.5).
https://arxiv.org/abs/2505.22380

The holomorphic part of the logarithmic period has zero constant coefficient.
Its degree-d coefficient for positive d is (3d)! divided by d times the cube of d!.
The resulting complex power series has radius of convergence 1/27.
-/

namespace OMA.S_arxiv_2505_22380

open scoped ENNReal

noncomputable def periodCoeff (d : ℕ) : ℂ :=
  ((3 * d).factorial : ℂ) / ((d : ℂ) * (d.factorial : ℂ) ^ 3)

theorem main :
    (FormalMultilinearSeries.ofScalars ℂ periodCoeff).radius = (1 / 27 : ℝ≥0∞) := by
  sorry

end OMA.S_arxiv_2505_22380
