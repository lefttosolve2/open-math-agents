import Mathlib

/-!
# x² + y² + z² = 2(xy + xz + yz) implies (x + y + z)/3 ≥ ∛(2xyz)

The question (Iranian olympiad): for positive reals `x, y, z` with `x² + y² + z² = 2(xy + xz + zy)`, prove `(x + y + z)/3 ≥ ∛(2xyz)`. The cube root is the real power `1/3`. Writing `s, q, r` for the elementary symmetric functions, the hypothesis says `s² = 4q`, and then the discriminant `((x − y)(y − z)(z − x))² = s²q² − 4q³ − 4s³r + 18sqr − 27r²` equals `r(s³ − 54r)/2`; so `s³ ≥ 54r`, i.e. `((x + y + z)/3)³ ≥ 2xyz`. Equality holds at `(1, 1, 4)`.

Source: https://math.stackexchange.com/questions/776931
-/

namespace OMA.S_mse_776931

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ^ 2 + y ^ 2 + z ^ 2 = 2 * (x * y + x * z + z * y) → (2 * x * y * z) ^ ((1 : ℝ) / 3) ≤ (x + y + z) / 3 := by
  sorry

end OMA.S_mse_776931
