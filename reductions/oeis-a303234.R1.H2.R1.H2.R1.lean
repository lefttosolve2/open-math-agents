import OMAReductions.R_oeis_a303234_R1_H2_R1

namespace OMA.R_oeis_a303234_R1_H2_R1_H2_R1

open OMA.S_oeis_a303234

/-- The extension from 451 through 25000. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 25000 →
  ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

/-- Remaining integers beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 25000 < n →
  ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

theorem main : H1 → H2 → OMA.R_oeis_a303234_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  exact (le_or_gt n 25000).elim (h1 n hlo) (h2 n)

end OMA.R_oeis_a303234_R1_H2_R1_H2_R1
