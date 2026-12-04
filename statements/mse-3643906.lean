import Mathlib

/-!
# (1 + cos t - i sin t)^n = 2^n cos^n(t/2) (cos(nt/2) - i sin(nt/2))

The question asks to prove `(1+cos θ - i sin θ)^n = 2^n cos^n(θ/2)(cos(nθ/2) - i sin(nθ/2))`.
Formalized here in `ℂ` for real `θ` and natural `n`.

Source: https://math.stackexchange.com/questions/3643906
-/

namespace OMA.S_mse_3643906

theorem main : ∀ (θ : ℝ) (n : ℕ), (1 + Complex.cos θ - Complex.I * Complex.sin θ) ^ n = 2 ^ n * Complex.cos (θ / 2) ^ n * (Complex.cos (n * θ / 2) - Complex.I * Complex.sin (n * θ / 2)) := by
  sorry

end OMA.S_mse_3643906
