import OMAStatements.S_oeis_a229927

/-!
# Reduction oeis-a229927.R1

For `n = 1`, `k = 1` gives `3·2 - 1 = 5` (proved here). For larger `n` the factor `4^n - 1` is divisible by `5`
exactly when `n` is even, which changes the residues of `(4^n - 1)·2^k - 1` modulo 5, so:

* `H1`: odd `n ≥ 3`;
* `H2`: even `n`.
-/

namespace OMA.R_oeis_a229927_R1

/-- Odd `n ≥ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → ∃ k : ℕ, n ≤ k ∧ ((4 ^ n - 1) * 2 ^ k - 1).Prime

/-- Even `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → ∃ k : ℕ, n ≤ k ∧ ((4 ^ n - 1) * 2 ^ k - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229927.main := by
  intro h1 h2 n hn
  rcases (by omega : n = 1 ∨ (3 ≤ n ∧ n % 2 = 1) ∨ (2 ≤ n ∧ n % 2 = 0)) with rfl | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨1, le_refl 1, by norm_num⟩
  · exact h1 n a b
  · exact h2 n a b

end OMA.R_oeis_a229927_R1
