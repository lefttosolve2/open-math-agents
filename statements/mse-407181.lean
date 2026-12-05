import Mathlib

/-!
# a^2 = 3k or a^2 = 3k + 1 for every integer a

The question asks to show that for any integer `a` there is an integer `k` with `a² = 3k` or `a² = 3k + 1`.
Formalized here: for every integer `a`, some integer `k` satisfies `a ^ 2 = 3 * k ∨ a ^ 2 = 3 * k + 1`.

Source: https://math.stackexchange.com/questions/407181
-/

namespace OMA.S_mse_407181

theorem main : ∀ a : ℤ, ∃ k : ℤ, a ^ 2 = 3 * k ∨ a ^ 2 = 3 * k + 1 := by
  sorry

end OMA.S_mse_407181
