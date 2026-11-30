import Mathlib

/-!
# Exponential majorant of the hyperbolic sine comparison profile

Mohamed Moussadek Maiza,
*Nahm-Kirchhoff Moduli Spaces, Hyperkähler Quotient and 2D Field theories*,
Lemma 6.13, Step 4, and the middle-interval estimate used in Corollary 6.14.
https://arxiv.org/abs/2610.03384

The hyperbolic sine profile with endpoint values dp and dq from (24) is
bounded by the exponential profile in (21). On the middle subinterval
the exponential profile has the uniform bound used in the corollary.
-/

namespace OMA.S_arxiv_2610_03384

noncomputable def profile (lam l dp dq t : ℝ) : ℝ :=
  Real.sinh (lam * (l - t)) / Real.sinh (lam * l) * dp +
    Real.sinh (lam * t) / Real.sinh (lam * l) * dq

noncomputable def majorant (lam l dp dq t : ℝ) : ℝ :=
  (dp * Real.exp (-lam * t) + dq * Real.exp (-lam * (l - t))) /
    (1 - Real.exp (-2 * (lam * l)))

theorem main : ∀ (lam l dp dq : ℝ), 0 < lam → 0 < l → 0 ≤ dp → 0 ≤ dq →
    (∀ t ∈ Set.Icc 0 l, profile lam l dp dq t ≤ majorant lam l dp dq t) ∧
    (∀ (δ : ℝ), 0 < δ → δ < 1 / 2 → ∀ t ∈ Set.Icc (δ * l) ((1 - δ) * l),
      majorant lam l dp dq t ≤
        (dp + dq) * Real.exp (-lam * (δ * l)) / (1 - Real.exp (-2 * (lam * l)))) := by
  sorry

end OMA.S_arxiv_2610_03384
