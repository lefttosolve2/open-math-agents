import Mathlib

/-!
# |x + y|·1{|x + y| ≥ 2a} ≤ 2(|x|·1{|x| ≥ a} + |y|·1{|y| ≥ a})

The question: prove `|x + y| · 𝟙{|x + y| ≥ 2a} ≤ 2(|x| · 𝟙{|x| ≥ a} + |y| · 𝟙{|y| ≥ a})`. Each indicator product is written as an `if`; `x, y, a` are any reals. If `|x + y| ≥ 2a` then `|x| ≥ a` or `|y| ≥ a`, and `|x + y| ≤ |x| + |y| ≤ 2 max(|x|, |y|)`.

Source: https://math.stackexchange.com/questions/4479137
-/

namespace OMA.S_mse_4479137

theorem main : ∀ x y a : ℝ, (if 2 * a ≤ |x + y| then |x + y| else 0) ≤ 2 * ((if a ≤ |x| then |x| else 0) + (if a ≤ |y| then |y| else 0)) := by
  sorry

end OMA.S_mse_4479137
