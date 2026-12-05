import Mathlib

/-!
# (n - 3^s)/2 is an integer for odd n with 3^s < n < 3^(s+1)

The question asks to show that if `n` is an odd integer with `3^s < n < 3^(s+1)` for some integer `s ≥ 0`, then `m = (n - 3^s)/2` is an integer, i.e. `2 ∣ n - 3^s`. Formalized for natural numbers `n, s`.

Source: https://math.stackexchange.com/questions/1173749
-/

namespace OMA.S_mse_1173749

theorem main : ∀ n s : ℕ, Odd n → 3 ^ s < n → n < 3 ^ (s + 1) → 2 ∣ n - 3 ^ s := by
  sorry

end OMA.S_mse_1173749
