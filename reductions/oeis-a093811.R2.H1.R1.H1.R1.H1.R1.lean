import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1

namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a093811

def H1 : Prop := ∀ n : ℕ, 799 ≤ n → n < 100000 → digitProductSum n < n
def H2 : Prop := ∀ n : ℕ, 100000 ≤ n → n < 1000000 → digitProductSum n < n
def H3 : Prop := ∀ n : ℕ, 1000000 ≤ n → n < 10000000 → digitProductSum n < n
def H4 : Prop := ∀ n : ℕ, 10000000 ≤ n → n < 100000000 → digitProductSum n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn hu
  by_cases g1 : n < 100000
  · exact h1 n (by omega) g1
  by_cases g2 : n < 1000000
  · exact h2 n (by omega) g2
  by_cases g3 : n < 10000000
  · exact h3 n (by omega) g3
  exact h4 n (by omega) hu

end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1
