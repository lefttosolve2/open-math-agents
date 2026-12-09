import OMAReductions.R_oeis_a072342_R1_H2_R1

namespace OMA.R_oeis_a072342_R1_H2_R1_H2_R1

open OMA.S_oeis_a072342

/-- The extension from 3151 through 10000. -/
def H1 : Prop :=
  ∀ n : ℕ, 3150 < n → n ≤ 10000 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1)

/-- The conjecture beyond the new verified interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a072342_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  exact (le_or_gt n 10000).elim (h1 n hlo) (h2 n)

end OMA.R_oeis_a072342_R1_H2_R1_H2_R1
