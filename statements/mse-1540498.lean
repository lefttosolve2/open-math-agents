import Mathlib

/-!
# In a ring where s³ = s for every s, 6 = 0

The question: let `S` be a ring in which every element satisfies `s³ − s = 0`; show `6 = 0` in `S`. Stated for any (not necessarily commutative) ring. Take `s = 2`: `2³ − 2 = 6`.

Source: https://math.stackexchange.com/questions/1540498
-/

namespace OMA.S_mse_1540498

theorem main : ∀ (S : Type) [Ring S], (∀ s : S, s ^ 3 - s = 0) → (6 : S) = 0 := by
  sorry

end OMA.S_mse_1540498
