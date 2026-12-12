import Mathlib

/-!
# A composite number n has a factor k with k ≤ √n

The question asks for a proof that a composite number `n` has a factor `k ≤ √n`.
Formalized here: for `n ≥ 2` that is not prime there is `k ≥ 2` with `k * k ≤ n` and `k ∣ n`.

Source: https://math.stackexchange.com/questions/247566
-/

namespace OMA.S_mse_247566

theorem main : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → ∃ k : ℕ, 2 ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  sorry

end OMA.S_mse_247566
