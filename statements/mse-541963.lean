import Mathlib

/-!
# If m = 3k+1 then m^2 = 3l+1

The question asks for a proof that the square of an integer of the form `3k + 1` is again of that form.
Formalized here: for an integer `m` with `m = 3 * k + 1` for some integer `k`, there is an integer `l` with `m ^ 2 = 3 * l + 1`.

Source: https://math.stackexchange.com/questions/541963
-/

namespace OMA.S_mse_541963

theorem main : ∀ m : ℤ, (∃ k : ℤ, m = 3 * k + 1) → ∃ l : ℤ, m ^ 2 = 3 * l + 1 := by
  sorry

end OMA.S_mse_541963
