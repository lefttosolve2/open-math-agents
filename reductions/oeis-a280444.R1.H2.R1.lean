import OMAReductions.R_oeis_a280444_R1

namespace OMA.R_oeis_a280444_R1_H2_R1

open OMA.S_oeis_a280444

/-- The extension from 5001 through 70000. -/
def H1 : Prop := ∀ n : ℕ, 5000 < n → n ≤ 70000 →
  ∃ m x y : ℕ, 0 < m ∧ n = p m + x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2

/-- The conjecture for integers beyond 70000. -/
def H2 : Prop := ∀ n : ℕ, 70000 < n →
  ∃ m x y : ℕ, 0 < m ∧ n = p m + x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a280444_R1.H2 := by
  intro h1 h2 n hlo
  exact (le_or_gt n 70000).elim (h1 n hlo) (h2 n)

end OMA.R_oeis_a280444_R1_H2_R1
