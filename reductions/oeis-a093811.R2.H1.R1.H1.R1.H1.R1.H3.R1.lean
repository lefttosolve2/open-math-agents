import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1

namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.S_oeis_a093811

def H1 : Prop := ∀ n : ℕ, 1000000 ≤ n → n < 3000000 → digitProductSum n < n
def H2 : Prop := ∀ n : ℕ, 3000000 ≤ n → n < 7000000 → digitProductSum n < n
def H3 : Prop := ∀ n : ℕ, 7000000 ≤ n → n < 9000000 → digitProductSum n < n
def H4 : Prop := ∀ n : ℕ, 9000000 ≤ n → n < 10000000 → digitProductSum n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n lo hi
  by_cases h1u : n < 3000000
  · exact h1 n (by omega) h1u
  by_cases h2u : n < 7000000
  · exact h2 n (by omega) h2u
  by_cases h3u : n < 9000000
  · exact h3 n (by omega) h3u
  exact h4 n (by omega) hi
end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H3_R1
