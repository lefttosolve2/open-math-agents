import Mathlib

/-!
# (x, y) ↦ 2ˣ(2y + 1) − 1 is a bijection ℕ² → ℕ

The question: show that `c : ℕ² → ℕ`, `c(x, y) = 2ˣ(2y + 1) − 1` is bijective. Surjective: `n + 1 = 2ᵏm` with `m` odd. Injective: if `2ᵃ(2b + 1) = 2ᶜ(2d + 1)` with `a ≤ c`, cancel `2ᵃ`; an odd number equals `2^{c−a}(2d + 1)` only if `c = a`, and then `b = d`.

Source: https://math.stackexchange.com/questions/1826356
-/

namespace OMA.S_mse_1826356

theorem main : Function.Bijective (fun p : ℕ × ℕ => 2 ^ p.1 * (2 * p.2 + 1) - 1) := by
  sorry

end OMA.S_mse_1826356
