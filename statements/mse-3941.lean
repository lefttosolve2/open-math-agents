import Mathlib

/-!
# sin 2x is not a polynomial in sin x

The question: `cos 2x = 2cos²x − 1` is a polynomial in `cos x`; can `sin 2x` be written as a polynomial in `sin x`? No. Stated: there is no real polynomial `p` with `sin 2x = p(sin x)` for all real `x`. The points `x = π/4` and `x = 3π/4` have the same sine, but `sin(π/2) = 1` and `sin(3π/2) = −1`.

Source: https://math.stackexchange.com/questions/3941
-/

namespace OMA.S_mse_3941

theorem main : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, Real.sin (2 * x) = p.eval (Real.sin x) := by
  sorry

end OMA.S_mse_3941
