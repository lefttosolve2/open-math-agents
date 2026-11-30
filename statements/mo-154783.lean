import Mathlib

/-!
# Improving a bound from Taylor's Theorem

Source: https://mathoverflow.net/questions/154783
-- Credit: @max-otc

Suppose `g : ℝ → ℝ` is `C^k` and there exists `ε > 0` such that
`ε < |g^(k)(x)| < ε⁻¹` for every real `x`.

Claims formalized:
* For `k = 1`, `g` has a unique root `z`, and there is a constant `C > 0`
  depending only on `ε` with `C |x - z| ≤ |g x| ≤ C⁻¹ |x - z|` for all `x`.
* For general `k ≥ 1`, the number of roots of `g` does not exceed `k`.

The source ends with "If `k = N`, …" and gives no precise claim there, so that
part is not formalized.
-/

namespace OMA.S_mo_154783

theorem main :
    (∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ, ContDiff ℝ 1 g →
        (∀ x, ε < |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| < ε⁻¹) →
        ∃! z : ℝ, g z = 0 ∧
          ∀ x, C * |x - z| ≤ |g x| ∧ |g x| ≤ C⁻¹ * |x - z|) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ g : ℝ → ℝ, ContDiff ℝ k g →
        (∀ x, ε < |iteratedDeriv k g x| ∧ |iteratedDeriv k g x| < ε⁻¹) →
        {x : ℝ | g x = 0}.encard ≤ k) := by
  sorry

end OMA.S_mo_154783
