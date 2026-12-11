import Mathlib

/-!
# lim_{x→1} (x^b − 1)/(x − 1) = b

The question: prove `lim_{x→1} (x^b − 1)/(x − 1) = b` for real `b`. The limit is taken over `x → 1`, `x ≠ 1`, with the real power `x^b`. The quotient is the slope of `x ↦ x^b` at `1`, whose derivative there is `b · 1^{b−1} = b`.

Source: https://math.stackexchange.com/questions/2347843
-/

namespace OMA.S_mse_2347843

theorem main : ∀ b : ℝ, Filter.Tendsto (fun x : ℝ => (x ^ b - 1) / (x - 1)) (nhdsWithin 1 {1}ᶜ) (nhds b) := by
  sorry

end OMA.S_mse_2347843
