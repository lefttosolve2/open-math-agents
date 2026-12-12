import OMAReductions.R_oeis_a093811_R2_H1_R1

namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1

open OMA.S_oeis_a093811

def H1 : Prop := ∀ n : ℕ, 799 ≤ n → n < 10^8 → digitProductSum n < n

def H2 : Prop := ∀ n : ℕ, 10^8 ≤ n → n < 10^11 → digitProductSum n < n

theorem main : H1 → H2 → OMA.R_oeis_a093811_R2_H1_R1.H1 := by
  intro lo mid n hn hu
  by_cases h8 : n < 10^8
  · exact lo n hn h8
  exact mid n (by omega) hu

end OMA.R_oeis_a093811_R2_H1_R1_H1_R1
