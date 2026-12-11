import Mathlib

/-!
# Infinitely many k with 5 ∤ k and 12k + 5 composite

The question asks to prove that there exist infinitely many integers `k` such that `k` is not divisible by `5` and `12k + 5` is composite. Formalized: above every bound there is a natural number `k` with these properties (composite means `> 1` and not prime). Take `k = 35N + 6`, so `12k + 5 = 7(60N + 11)`.

Source: https://math.stackexchange.com/questions/63080
-/

namespace OMA.S_mse_63080

theorem main : ∀ N : ℕ, ∃ k : ℕ, N < k ∧ ¬ 5 ∣ k ∧ 1 < 12 * k + 5 ∧ ¬ Nat.Prime (12 * k + 5) := by
  sorry

end OMA.S_mse_63080
