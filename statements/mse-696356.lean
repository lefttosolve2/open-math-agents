import Mathlib

/-!
# A field of order 2ⁿ has characteristic 2

The question: let `F` be a field of order `2ⁿ`; prove that the characteristic of `F` is `2`. A finite field has prime characteristic `p` and order a positive power of `p`; then `p ∣ 2ⁿ`, so `p = 2`.

Source: https://math.stackexchange.com/questions/696356
-/

namespace OMA.S_mse_696356

theorem main : ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), Fintype.card F = 2 ^ n → ringChar F = 2 := by
  sorry

end OMA.S_mse_696356
