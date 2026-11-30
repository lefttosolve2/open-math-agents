import Mathlib

/-!
# A pointwise weak-Lorentz bound from a one-sided slope bound

Tuoc Phan and Atanas G. Stefanov, *Optimal Decay Exponents for Fractional
Burgers Rarefaction Waves*, the bound immediately before Equation (3.5).
https://arxiv.org/abs/2610.42125

At positive time t, a profile with derivative at most 1/t obeys the
pointwise bound of the paper in terms of its critical weak-Lorentz norm.
The supremum defining the norm raised to the critical power is taken in
the extended nonnegative reals.
-/

namespace OMA.S_arxiv_2610_42125

open MeasureTheory Set
open scoped ENNReal

noncomputable def weakPower (q : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ s : Ioi (0 : ℝ), ENNReal.ofReal ((s : ℝ) ^ q) * volume {y | (s : ℝ) < |f y|}

theorem main : ∀ (α t : ℝ) (f : ℝ → ℝ), 1 < α → α < 2 → 0 < t →
    Differentiable ℝ f → (∀ y, deriv f y ≤ 1 / t) →
    let q := 1 / (α - 1)
    ∀ x, ENNReal.ofReal (t / (2 : ℝ) ^ (q + 1) * |f x| ^ (q + 1)) ≤ weakPower q f := by
  sorry

end OMA.S_arxiv_2610_42125
