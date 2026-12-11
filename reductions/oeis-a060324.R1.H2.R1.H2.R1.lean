import OMAReductions.R_oeis_a060324_R1_H2_R1

/-! Separate the checked interval 2201 through 20000 from the remaining tail. -/

namespace OMA.R_oeis_a060324_R1_H2_R1_H2_R1

open OMA.S_oeis_a060324

def H1 : Prop := ∀ n : ℕ, 2201 ≤ n → n ≤ 20000 → ∃ q, Good n q

def H2 : Prop := ∀ n : ℕ, 20000 < n → ∃ q, Good n q

theorem main : H1 → H2 → OMA.R_oeis_a060324_R1_H2_R1.H2 := by
  intro finite tail n hn
  rcases le_or_gt n 20000 with h | h
  · exact finite n (by omega) h
  · exact tail n h

end OMA.R_oeis_a060324_R1_H2_R1_H2_R1
