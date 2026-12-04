import Mathlib

/-!
# Every postage of at least 64 cents is made from 5 and 17 cent stamps

The question asks to prove by induction that postage of `64` cents or more can be made with `5`- and `17`-cent stamps.
Formalized here as: every `n ≥ 64` is `5a + 17b` for some naturals `a, b`.

Source: https://math.stackexchange.com/questions/2465555
-/

namespace OMA.S_mse_2465555

theorem main : ∀ n : ℕ, 64 ≤ n → ∃ a b : ℕ, n = 5 * a + 17 * b := by
  sorry

end OMA.S_mse_2465555
