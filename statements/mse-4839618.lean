import Mathlib

/-!
# tan(3ⁿ⁺¹θ) − tan θ = 2 Σ_{r=0}^{n} sin(3ʳθ)/cos(3ʳ⁺¹θ)

The question: with `P = tan(3ⁿ⁺¹θ) − tan θ` and `Q = Σ_{r=0}^{n} sin(3ʳθ)/cos(3ʳ⁺¹θ)`, prove `P = 2Q`. Stated where every term is defined: `cos(3ʳθ) ≠ 0` for `0 ≤ r ≤ n + 1`. `tan 3y − tan y = sin 2y/(cos 3y cos y) = 2 sin y/cos 3y`, and the sum telescopes.

Source: https://math.stackexchange.com/questions/4839618
-/

namespace OMA.S_mse_4839618

theorem main : ∀ (θ : ℝ) (n : ℕ), (∀ r : ℕ, r ≤ n + 1 → Real.cos (3 ^ r * θ) ≠ 0) → Real.tan (3 ^ (n + 1) * θ) - Real.tan θ = 2 * ∑ r ∈ Finset.range (n + 1), Real.sin (3 ^ r * θ) / Real.cos (3 ^ (r + 1) * θ) := by
  sorry

end OMA.S_mse_4839618
