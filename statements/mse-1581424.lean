import Mathlib

/-!
# An integer matrix with odd determinant has A^k ≡ I (mod 2) for some k ≥ 1

The question: `A` is an `n × n` matrix with entries in `ℤ` and odd determinant; show that for some positive integer `k` all entries of `A^k − I` are even. Reduced mod 2, `A` has determinant `1`, so it is a unit in the finite monoid of `n × n` matrices over `ℤ/2`; take `k` its order.

Source: https://math.stackexchange.com/questions/1581424
-/

namespace OMA.S_mse_1581424

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), Odd A.det → ∃ k : ℕ, 0 < k ∧ ∀ i j, (2 : ℤ) ∣ (A ^ k - 1) i j := by
  sorry

end OMA.S_mse_1581424
