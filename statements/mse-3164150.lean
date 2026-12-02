import Mathlib

/-!
# 2N is countable via the bijection n ↦ n/2

The question asks whether the map `f(n) = n/2` is a bijection from `2ℕ` to `ℕ`, which would show that `2ℕ` is countable.
Formalized here: there is a bijection between the even natural numbers `{n : ℕ // 2 ∣ n}` and `ℕ`.

Source: https://math.stackexchange.com/questions/3164150
-/

namespace OMA.S_mse_3164150

theorem main : Nonempty ({n : ℕ // 2 ∣ n} ≃ ℕ) := by
  sorry

end OMA.S_mse_3164150
