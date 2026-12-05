import Mathlib

/-!
# If 2^n - 1 is prime then n divides 2^n - 2

The question asks to show that if `p = 2^n - 1` is prime then `n ∣ 2^n - 2`. A prime of this form forces `n` to be prime, and then Fermat's little theorem gives `2^n ≡ 2 (mod n)`.

Source: https://math.stackexchange.com/questions/113879
-/

namespace OMA.S_mse_113879

theorem main : ∀ n : ℕ, (2 ^ n - 1).Prime → n ∣ 2 ^ n - 2 := by
  sorry

end OMA.S_mse_113879
