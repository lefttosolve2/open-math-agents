import Mathlib

/-!
# ∛(2 + √5) + ∛(2 − √5) = 1

The question: show that `∛(2 + √5) + ∛(2 − √5) = 1` by algebra. Stated with real cube roots: any reals `u, v` with `u³ = 2 + √5` and `v³ = 2 − √5` satisfy `u + v = 1`. Then `(uv)³ = −1`, so `uv = −1`, and `s = u + v` satisfies `s³ = 4 − 3s`, i.e. `(s − 1)(s² + s + 4) = 0`, whose only real root is `1`.

Source: https://math.stackexchange.com/questions/937073
-/

namespace OMA.S_mse_937073

theorem main : ∀ u v : ℝ, u ^ 3 = 2 + Real.sqrt 5 → v ^ 3 = 2 - Real.sqrt 5 → u + v = 1 := by
  sorry

end OMA.S_mse_937073
