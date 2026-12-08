import Mathlib

/-!
# The derivative of xˣ is xˣ(ln x + 1) for x > 0

The question: how does one compute the derivative of `x^x`? Stated on the domain `x > 0`, with `x^x` the real power: `t ↦ t^t` has derivative `x^x (ln x + 1)` at every `x > 0`. Writing `x^x = e^{x ln x}`, the chain and product rules give `e^{x ln x}(ln x + 1)`.

Source: https://math.stackexchange.com/questions/534820
-/

namespace OMA.S_mse_534820

theorem main : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => t ^ t) (x ^ x * (Real.log x + 1)) x := by
  sorry

end OMA.S_mse_534820
