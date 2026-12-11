import Mathlib

/-!
# (3n)! / (3!)^n is an integer

The question asks to prove that `(3n)! / (3!)^n` is an integer for `n ≥ 0`, i.e. `(3!)^n ∣ (3n)!`.

Source: https://math.stackexchange.com/questions/1311466
-/

namespace OMA.S_mse_1311466

theorem main : ∀ n : ℕ, (Nat.factorial 3) ^ n ∣ Nat.factorial (3 * n) := by
  sorry

end OMA.S_mse_1311466
