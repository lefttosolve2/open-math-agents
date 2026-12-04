import Mathlib

/-!
# (a−b)(c−d) + (a−c)(b−d) + (d−a)(b−c) ≥ 0 when a + d = b + c

The question asks: let `a, b, c, d` be real numbers with `a + d = b + c`; prove `(a-b)(c-d) + (a-c)(b-d) + (d-a)(b-c) ≥ 0`.

Source: https://math.stackexchange.com/questions/1587230
-/

namespace OMA.S_mse_1587230

theorem main : ∀ a b c d : ℝ, a + d = b + c → (a - b) * (c - d) + (a - c) * (b - d) + (d - a) * (b - c) ≥ 0 := by
  sorry

end OMA.S_mse_1587230
