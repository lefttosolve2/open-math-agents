import Mathlib

/-!
# s₁ = a/2, 2s_{n+1} = s_n² + a converges for 0 < a ≤ 1

The question: let `0 < a ≤ 1`, `s₁ = a/2` and `2s_{n+1} = s_n² + a`; show that the sequence converges. Indexed from `0` here. By induction `0 ≤ s_n ≤ 1`, and `2(s_{n+2} − s_{n+1}) = (s_{n+1} − s_n)(s_{n+1} + s_n)` makes it increasing, so it converges.

Source: https://math.stackexchange.com/questions/2907604
-/

namespace OMA.S_mse_2907604

theorem main : ∀ (a : ℝ) (s : ℕ → ℝ), 0 < a → a ≤ 1 → s 0 = a / 2 → (∀ n, 2 * s (n + 1) = s n ^ 2 + a) → ∃ L : ℝ, Filter.Tendsto s Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2907604
