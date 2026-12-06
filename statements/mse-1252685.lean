import Mathlib

/-!
# If log x/(b − c) = log y/(c − a) = log z/(a − b), then x^(b+c−a) y^(c+a−b) z^(a+b−c) = 1

The question: given `log x/(b − c) = log y/(c − a) = log z/(a − b)`, show `x^{b+c−a}·y^{c+a−b}·z^{a+b−c} = 1`. Stated for positive reals `x, y, z` with the common ratio written as `k`: `log x = k(b − c)`, `log y = k(c − a)`, `log z = k(a − b)`. The logarithm of the product is `k[(b + c − a)(b − c) + (c + a − b)(c − a) + (a + b − c)(a − b)] = 0`.

Source: https://math.stackexchange.com/questions/1252685
-/

namespace OMA.S_mse_1252685

theorem main : ∀ x y z a b c k : ℝ, 0 < x → 0 < y → 0 < z → Real.log x = k * (b - c) → Real.log y = k * (c - a) → Real.log z = k * (a - b) → x ^ (b + c - a) * y ^ (c + a - b) * z ^ (a + b - c) = 1 := by
  sorry

end OMA.S_mse_1252685
