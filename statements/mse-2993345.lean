import Mathlib

/-!
# f(x) = x|x| is a bijection of R

The question asks to prove that `f : ℝ → ℝ`, `f(x) = x|x|` is a bijection.
Formalized here as `Function.Bijective (fun x : ℝ => x * |x|)`.

Source: https://math.stackexchange.com/questions/2993345
-/

namespace OMA.S_mse_2993345

theorem main : Function.Bijective (fun x : ℝ => x * |x|) := by
  sorry

end OMA.S_mse_2993345
