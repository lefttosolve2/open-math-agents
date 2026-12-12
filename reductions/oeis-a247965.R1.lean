import OMAStatements.S_oeis_a247965

/-!
# Reduction oeis-a247965.R1

For `n = 1`, `k = 1` gives `1·1 + 1 = 2` (proved here). For `n ≥ 2` the term `2k^2 + 1` forces `k = 1` or `3 ∣ k`, and each
further multiplier `m` adds a congruence condition on `k`; the parity of `n` decides whether the largest
multiplier is even or odd, so:

* `H1`: even `n ≥ 2`;
* `H2`: odd `n ≥ 3`.
-/

namespace OMA.R_oeis_a247965_R1

/-- Even `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → (m * k ^ 2 + 1).Prime

/-- Odd `n ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → (m * k ^ 2 + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247965.main := by
  intro h1 h2 n hn
  rcases (by omega : n = 1 ∨ (2 ≤ n ∧ n % 2 = 0) ∨ (3 ≤ n ∧ n % 2 = 1)) with rfl | ⟨a, b⟩ | ⟨a, b⟩
  · refine ⟨1, Nat.one_pos, fun m hm1 hm2 => ?_⟩
    obtain rfl : m = 1 := by omega
    norm_num
  · exact h1 n a b
  · exact h2 n a b

end OMA.R_oeis_a247965_R1
