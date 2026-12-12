import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
open OMA.S_oeis_a093811
def H1 : Prop := ∀ n : ℕ, 15000000 ≤ n → n < 17500000 → ¬ ((n/100000=158 ∧ n%100=96) ∨ (n/100000=159 ∧ n%100=96)) → digitProductSum n < n
def H2 : Prop := ∀ n : ℕ, 15000000 ≤ n → n < 17500000 → ((n/100000=158 ∧ n%100=96) ∨ (n/100000=159 ∧ n%100=96)) → digitProductSum n < n
theorem main : H1 → H2 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 n lo hi
  by_cases h : ((n/100000=158 ∧ n%100=96) ∨ (n/100000=159 ∧ n%100=96))
  · exact h2 n lo hi h
  · exact h1 n lo hi h
end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
