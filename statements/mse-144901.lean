import Mathlib

/-!
# (2 + i)^n + (2 − i)^n is real for every natural n

The question: show that for all `n ∈ ℕ`, `(2 + i)^n + (2 − i)^n ∈ ℝ`. Formalized as: its imaginary part is `0`. The proof notes `2 − i` is the conjugate of `2 + i`, so the sum is `z + conj z`.

Source: https://math.stackexchange.com/questions/144901
-/

namespace OMA.S_mse_144901

theorem main : ∀ n : ℕ, ((2 + Complex.I) ^ n + (2 - Complex.I) ^ n).im = 0 := by
  sorry

end OMA.S_mse_144901
