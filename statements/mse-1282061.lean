import Mathlib

/-!
# a_n = 2 - a_{n-1}/2 with a_0 = 4/3 is constant

The question asks: a sequence is defined by a value `a_0` and `a_n = 2 - (1/2) a_{n-1}` for `n ≥ 1`. With `a_0 = 4/3`, show by induction that the sequence is constant.
Formalized here for a real sequence: every term equals `4/3`.

Source: https://math.stackexchange.com/questions/1282061
-/

namespace OMA.S_mse_1282061

theorem main : ∀ a : ℕ → ℝ, a 0 = 4 / 3 → (∀ n, a (n + 1) = 2 - a n / 2) → ∀ n, a n = 4 / 3 := by
  sorry

end OMA.S_mse_1282061
