import Mathlib

/-!
# (1-a)(1-b)(1-c)(1-d) > 1-a-b-c-d for a, b, c, d in (0, 1)

The question asks for a proof that `(1-a)(1-b)(1-c)(1-d) > 1-a-b-c-d` for reals strictly between `0` and `1`.
Formalized here: for reals `a, b, c, d` in `(0, 1)`, that inequality.

Source: https://math.stackexchange.com/questions/536048
-/

namespace OMA.S_mse_536048

theorem main : ∀ a b c d : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 → 0 < d → d < 1 →
    (1 - a) * (1 - b) * (1 - c) * (1 - d) > 1 - a - b - c - d := by
  sorry

end OMA.S_mse_536048
