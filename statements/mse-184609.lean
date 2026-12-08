import Mathlib

/-!
# n⁵ and n have the same last decimal digit

The question: why is the last digit of `n⁵` the same as the last digit of `n`? Stated for natural `n` as `n⁵ ≡ n (mod 10)`. Since `n⁵ mod 10` depends only on `n mod 10`, it suffices to check the ten residues.

Source: https://math.stackexchange.com/questions/184609
-/

namespace OMA.S_mse_184609

theorem main : ∀ n : ℕ, n ^ 5 % 10 = n % 10 := by
  sorry

end OMA.S_mse_184609
