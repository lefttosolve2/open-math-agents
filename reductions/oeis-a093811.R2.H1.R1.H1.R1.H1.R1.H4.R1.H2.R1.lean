import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1
namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
open OMA.S_oeis_a093811
def H1 : Prop := ∀ n : ℕ, 30000000 ≤ n → n < 40000000 → digitProductSum n < n
def H2 : Prop := ∀ n : ℕ, 40000000 ≤ n → n < 60000000 → digitProductSum n < n
def H3 : Prop := ∀ n : ℕ, 60000000 ≤ n → n < 80000000 → digitProductSum n < n
def H4 : Prop := ∀ n : ℕ, 80000000 ≤ n → n < 100000000 → digitProductSum n < n
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 n lo hi
  by_cases s1 : n < 40000000
  · exact h1 n (by omega) s1
  by_cases s2 : n < 60000000
  · exact h2 n (by omega) s2
  by_cases s3 : n < 80000000
  · exact h3 n (by omega) s3
  exact h4 n (by omega) hi
end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
