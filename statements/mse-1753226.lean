import Mathlib

/-!
# The pigeonhole principle: no injection from a larger finite set

The question asks to show that if `A` has `m` elements, `B` has `n` elements and `m > n`, then no `f : A → B` is injective.
Formalized here: for finite types with `card B < card A`, no function `A → B` is injective.

Source: https://math.stackexchange.com/questions/1753226
-/

namespace OMA.S_mse_1753226

theorem main : ∀ (A B : Type) [Fintype A] [Fintype B], Fintype.card B < Fintype.card A → ∀ f : A → B, ¬ Function.Injective f := by
  sorry

end OMA.S_mse_1753226
