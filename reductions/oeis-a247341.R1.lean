import OMAStatements.S_oeis_a247341

/-!
# Reduction oeis-a247341.R1

Here `(10^k - 1)/3 = 33…3` (`k` threes), so the number is `2^n` followed by `k` threes. It is `≡ 2^n (mod 3)`,
never divisible by 3; the residue is `2` for odd `n` and `1` for even `n`, so the two
parities are treated separately. The case `n = 0` is `13` (`k = 1`, proved here). So:

* `H1`: odd `n`;
* `H2`: even `n ≥ 2`.
-/

namespace OMA.R_oeis_a247341_R1

/-- Odd `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ (2 ^ n * 10 ^ k + (10 ^ k - 1) / 3).Prime

/-- Even `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → ∃ k : ℕ, 1 ≤ k ∧ (2 ^ n * 10 ^ k + (10 ^ k - 1) / 3).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247341.main := by
  intro h1 h2 n
  rcases (by omega : n = 0 ∨ n % 2 = 1 ∨ (2 ≤ n ∧ n % 2 = 0)) with rfl | h | ⟨a, b⟩
  · exact ⟨1, le_refl 1, by norm_num⟩
  · exact h1 n h
  · exact h2 n a b

end OMA.R_oeis_a247341_R1
