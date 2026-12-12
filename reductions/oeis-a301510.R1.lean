import OMAStatements.S_oeis_a301510

/-!
# Reduction oeis-a301510.R1: `p = 3` and odd primes by residue modulo 4

For `p = 3`, `b = 1` gives `(2^3 + 1^3)/3 = 3`, a prime (proved here). For `p ≥ 5` the prime divisors of
`((b+1)^p + b^p)/(2b+1)` are `≡ 1 (mod 2p)` (apart from p itself); the remaining primes are split by their class
modulo 4 so that each class can be attacked separately:

* `H1`: `p ≡ 1 (mod 4)`;
* `H2`: `p ≡ 3 (mod 4)`, `p ≥ 7`.
-/

namespace OMA.R_oeis_a301510_R1

/-- `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ b : ℕ, 0 < b ∧ (((b + 1) ^ p + b ^ p) / (2 * b + 1)).Prime

/-- `p ≡ 3 (mod 4)`, `p ≥ 7`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 →
    ∃ b : ℕ, 0 < b ∧ (((b + 1) ^ p + b ^ p) / (2 * b + 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301510.main := by
  intro h1 h2 p hp h2p
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2p
    · exact h
  have hge := hp.two_le
  rcases (by omega : p % 4 = 1 ∨ p = 3 ∨ (7 ≤ p ∧ p % 4 = 3)) with h | rfl | ⟨a, b⟩
  · exact h1 p hp h
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact h2 p hp a b

end OMA.R_oeis_a301510_R1
