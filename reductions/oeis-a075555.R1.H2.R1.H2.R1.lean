import OMAReductions.R_oeis_a075555_R1_H2_R1

namespace OMA.R_oeis_a075555_R1_H2_R1_H2_R1

/-- Every checked odd non-square is a square minus a prime. -/
def H1 : Prop := ∀ n : ℕ, Odd n → (¬ ∃ m : ℕ, n = m ^ 2) → 300 < n → n ≤ 50000 →
  ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

/-- The odd non-squares beyond 50000. -/
def H2 : Prop := ∀ n : ℕ, Odd n → (¬ ∃ m : ℕ, n = m ^ 2) → 50000 < n →
  ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a075555_R1_H2_R1.H2 := by
  intro h1 h2 n ho hsq hlo
  exact (le_or_gt n 50000).elim (h1 n ho hsq hlo) (h2 n ho hsq)

end OMA.R_oeis_a075555_R1_H2_R1_H2_R1
