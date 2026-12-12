import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1

namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.S_oeis_a093811

def H1 : Prop := ∀ n : ℕ, 3000000 ≤ n → n < 3985686 → digitProductSum n < n
def H2 : Prop := ∀ n : ℕ, 3985686 ≤ n → n < 4995899 → digitProductSum n < n
def H3 : Prop := ∀ n : ℕ, 4995899 ≤ n → n < 5975999 → digitProductSum n < n
def H4 : Prop := ∀ n : ℕ, 5975999 ≤ n → n < 7000000 → digitProductSum n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n lo hi
  by_cases z1 : n < 3985686
  · exact h1 n (by omega) z1
  by_cases z2 : n < 4995899
  · exact h2 n (by omega) z2
  by_cases z3 : n < 5975999
  · exact h3 n (by omega) z3
  exact h4 n (by omega) hi

end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
