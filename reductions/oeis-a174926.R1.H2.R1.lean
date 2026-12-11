import OMAReductions.R_oeis_a174926_R1

/-! Extend the verified range for square embeddings in primes. -/

namespace OMA.R_oeis_a174926_R1_H2_R1

open OMA.S_oeis_a174926

/-- Certify all indices from 6 through 255 by explicit prime witnesses. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → n ≤ 255 → ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p n

/-- The remaining indices beyond the certified prefix. -/
def H2 : Prop := ∀ n : ℕ, 255 < n → ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p n

theorem main : H1 → H2 → OMA.R_oeis_a174926_R1.H2 := by
  intro finite tail n hn
  by_cases small : n ≤ 255
  · exact finite n hn small
  · exact tail n (by omega)

end OMA.R_oeis_a174926_R1_H2_R1
