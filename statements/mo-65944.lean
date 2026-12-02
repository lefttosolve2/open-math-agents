import Mathlib

/-!
# Morera-type theorem for circles and translates/dilates of closed contours

Source: https://mathoverflow.net/questions/65944
(Stein and Shakarchi, *Complex Analysis*, Chapter 2, Problem 2).

If `f : ℂ → ℂ` is continuous and its contour integral vanishes over all circles `C(c, r)`,
then `f` is entire. More generally, the same holds if `f` has vanishing contour integrals over
all translates and positive dilates `c + r * γ` of any closed piecewise-differentiable contour
`γ : [a, b] → ℂ` with nonzero signed enclosed area (`∫ t in a..b, starRingEnd ℂ (γ t) * γ' t ≠ 0`).
-/

namespace OMA.S_mo_65944

theorem main :
    (∀ f : ℂ → ℂ, Continuous f →
      (∀ (c : ℂ) (r : ℝ), 0 < r → (∮ z in C(c, r), f z) = 0) →
      Differentiable ℂ f) ∧
    (∀ (a b : ℝ) (γ γ' : ℝ → ℂ), a ≤ b →
      ContinuousOn γ (Set.Icc a b) → γ a = γ b →
      (∃ s : Finset ℝ, ∀ t ∈ Set.Ioo a b, t ∉ s → HasDerivAt γ (γ' t) t) →
      IntervalIntegrable γ' MeasureTheory.volume a b →
      (∫ t in a..b, starRingEnd ℂ (γ t) * γ' t) ≠ 0 →
      ∀ f : ℂ → ℂ, Continuous f →
      (∀ (c : ℂ) (r : ℝ), 0 < r →
        (∫ t in a..b, f (c + (r : ℂ) * γ t) * ((r : ℂ) * γ' t)) = 0) →
      Differentiable ℂ f) := by
  sorry

end OMA.S_mo_65944
