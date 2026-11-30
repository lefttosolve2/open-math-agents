import Mathlib

/-!
# Positivity of the Benjamin–Feir index for wave numbers above two

Vera Mikyoung Hur and Zhao Yang, *Unstable Stokes waves*,
the large-wave-number sign bound in the proof of Corollary 5.4.
https://arxiv.org/abs/2010.10766

The index in equation (5.29) is strictly positive throughout the interval
(2, ∞). This is the analytic sign estimate used beyond the bounded interval
treated by validated numerics.
-/

namespace OMA.S_arxiv_2010_10766

noncomputable def instabilityIndex (k : ℝ) : ℝ :=
  let c := Real.cosh (2 * k)
  let s := Real.sinh (2 * k)
  8 * c + 24 * k * s + 2 * k * Real.sinh (4 * k) + 19 * c ^ 2 - 8 * c ^ 3 -
    10 * c ^ 4 - 8 * k ^ 2 * c ^ 2 - 28 * k ^ 2 + 8 * k * c ^ 3 * s - 9

theorem main : ∀ k : ℝ, 2 < k → 0 < instabilityIndex k := by
  sorry

end OMA.S_arxiv_2010_10766
