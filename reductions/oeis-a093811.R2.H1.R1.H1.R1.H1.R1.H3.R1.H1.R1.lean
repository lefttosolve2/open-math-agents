import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1

namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
open OMA.S_oeis_a093811

def H1 : Prop := ∀ n : ℕ, 1000000 ≤ n → n < 1713374 → digitProductSum n < n
def H2 : Prop := ∀ n : ℕ, 1713374 ≤ n → n < 2389765 → digitProductSum n < n
def H3 : Prop := ∀ n : ℕ, 2389765 ≤ n → n < 3000000 → digitProductSum n < n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 n lo hi
  by_cases z1 : n < 1713374
  · exact h1 n (by omega) z1
  by_cases z2 : n < 2389765
  · exact h2 n (by omega) z2
  exact h3 n (by omega) hi

end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
