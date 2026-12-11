import Mathlib

/-!
# A nonzero solution of the system forces a, b, c into harmonic progression

The question asks to prove that if the system `x + 2ay + az = 0`, `x + 3by + bz = 0`, `x + 4cy + cz = 0` has a non-zero solution then `a, b, c` are in harmonic progression.
Formalized here over the reals for nonzero `a, b, c` (so that the reciprocals exist), with harmonic progression stated as `2/b = 1/a + 1/c`.

Source: https://math.stackexchange.com/questions/13107
-/

namespace OMA.S_mse_13107

theorem main : ∀ a b c x y z : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → (x, y, z) ≠ (0, 0, 0) → x + 2 * a * y + a * z = 0 → x + 3 * b * y + b * z = 0 → x + 4 * c * y + c * z = 0 → 2 / b = 1 / a + 1 / c := by
  sorry

end OMA.S_mse_13107
