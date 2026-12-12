import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1

namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1

open OMA.S_oeis_a093811

def H1 : Prop := ∀ n : ℕ, 10000000 ≤ n → n < 30000000 → digitProductSum n < n
def H2 : Prop := ∀ n : ℕ, 30000000 ≤ n → n < 100000000 → digitProductSum n < n

theorem main : H1 → H2 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 n hn hu
  by_cases g1 : n < 30000000
  · exact h1 n (by omega) g1
  exact h2 n (by omega) hu

end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1
