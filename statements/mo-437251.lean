import Mathlib

/-!
# When can convolutional integral operators be sampled

Source: https://mathoverflow.net/questions/437251
Credit: @marcusbuffett

For any nonzero smooth kernel there is a positive error threshold
below which no finite set of sample points works on the uniform
unit ball. The witnesses are smooth, hence belong to the stated
Hölder class on the compact time interval. They vanish at all sample
points, so the obstruction also applies to arbitrary sample weights.
-/

open scoped ContDiff InnerProductSpace Interval

namespace OMA.S_mo_437251

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (κ : ℝ → E), ContDiff ℝ ∞ κ →
    (∃ x ∈ Set.Ioo 0 T, κ (T - x) ≠ 0) →
    ∃ ε > (0 : ℝ), ∀ s : Finset ℝ, ∃ f : ℝ → E,
      ContDiff ℝ ∞ f ∧ (∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ 1) ∧
      (∀ t ∈ s, f t = 0) ∧
      ε < ∫ t in (0 : ℝ)..T, ⟪f t, κ (T - t)⟫_ℝ := by
  sorry

end OMA.S_mo_437251
