import Mathlib

/-!
# A ring element can have a left inverse and no right inverse

The question asks for a ring element with a left inverse but no right inverse. In the ring of `ℚ`-linear maps on sequences `ℕ → ℚ`, the right shift `S f = (0, f 0, f 1, …)` has the left inverse `L f = (f 1, f 2, …)`, since `L S = 1`; and `S c = 1` is impossible for every `c`, since `S c` sends every sequence to one that is `0` at index `0`.

Source: https://math.stackexchange.com/questions/70777
-/

namespace OMA.S_mse_70777

theorem main : ∃ (R : Type) (_ : Ring R) (a b : R), b * a = 1 ∧ ∀ c : R, a * c ≠ 1 := by
  sorry

end OMA.S_mse_70777
