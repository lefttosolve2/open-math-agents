import Mathlib

/-!
# Among any 5 integers some 3 have a sum divisible by 3

The question asks for a proof that among any `5` integers there are `3` whose sum is divisible by `3`.
Formalized here: for any integers `a 0, …, a 4`, there are indices `i < j < k` with `3 ∣ a i + a j + a k`.

Source: https://math.stackexchange.com/questions/1554573
-/

namespace OMA.S_mse_1554573

theorem main : ∀ a : Fin 5 → ℤ, ∃ i j k : Fin 5, i < j ∧ j < k ∧ (3 : ℤ) ∣ a i + a j + a k := by
  sorry

end OMA.S_mse_1554573
