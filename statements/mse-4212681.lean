import Mathlib

/-!
# Σ (sin(sin n))ⁿ converges

The question: show that `Σ_{n ≥ 1} (sin(sin n))ⁿ` converges (the book says it does; the terms change sign). It converges absolutely: `|sin n| ≤ 1 < π/2`, and `sin` is increasing on `[−π/2, π/2]`, so `|sin(sin n)| ≤ sin 1 < 1`, and the series is dominated by the geometric series `Σ (sin 1)ⁿ`. The `n = 0` term is `1` here; one extra term does not change convergence.

Source: https://math.stackexchange.com/questions/4212681
-/

namespace OMA.S_mse_4212681

theorem main : Summable (fun n : ℕ => Real.sin (Real.sin n) ^ n) := by
  sorry

end OMA.S_mse_4212681
