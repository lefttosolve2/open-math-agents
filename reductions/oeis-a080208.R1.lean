import OMAStatements.S_oeis_a080208

/-!
# Reduction oeis-a080208.R1: `n = 1` and generalized Fermat primes `(k+1)^(2^n) + k^(2^n)`, `n ≥ 2`

For `n = 1`, `k = 1` gives `2^2 + 1^2 = 5` (proved here). For `n ≥ 2` every prime factor of
`(k+1)^(2^n) + k^(2^n)` is `≡ 1 (mod 2^(n+1))`; small n can be settled by exhibiting an explicit
prime, while the general n is open. So:

* `H1`: `2 ≤ n ≤ 10`;
* `H2`: `n ≥ 11`.
-/

namespace OMA.R_oeis_a080208_R1

/-- `2 ≤ n ≤ 10`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 10 → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))

/-- `n ≥ 11`. -/
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080208.main := by
  intro h1 h2 n hn
  rcases (by omega : n = 1 ∨ (2 ≤ n ∧ n ≤ 10) ∨ 11 ≤ n) with rfl | ⟨a, b⟩ | h
  · exact ⟨1, by norm_num⟩
  · exact h1 n a b
  · exact h2 n h

end OMA.R_oeis_a080208_R1
