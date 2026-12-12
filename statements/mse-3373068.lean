import Mathlib

/-!
# (m!)^3 (n!)^4 divides (3m)! (4n)!

The question asks to prove that `(3m)!(4n)!` is divisible by `(m!)^3(n!)^4` for all `m, n ∈ ℕ`.

Source: https://math.stackexchange.com/questions/3373068
-/

namespace OMA.S_mse_3373068

theorem main : ∀ m n : ℕ, (Nat.factorial m) ^ 3 * (Nat.factorial n) ^ 4 ∣ Nat.factorial (3 * m) * Nat.factorial (4 * n) := by
  sorry

end OMA.S_mse_3373068
