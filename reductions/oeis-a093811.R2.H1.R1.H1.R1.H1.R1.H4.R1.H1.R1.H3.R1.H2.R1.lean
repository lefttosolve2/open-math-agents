import OMAReductions.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
namespace OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
open OMA.S_oeis_a093811
def H1 : Prop := ∀ n:ℕ, 17500000≤n → n<20000000 → ((n/100000=178 ∧ n%100=88)) → digitProductSum n<n
def H2 : Prop := ∀ n:ℕ, 17500000≤n → n<20000000 → ((n/100000=179 ∧ n%100=88)) → digitProductSum n<n
def H3 : Prop := ∀ n:ℕ, 17500000≤n → n<20000000 → ((n/100000=198 ∧ n%100=96)) → digitProductSum n<n
def H4 : Prop := ∀ n:ℕ, 17500000≤n → n<20000000 → ((n/100000=199 ∧ n%100=88) ∨ (n/100000=199 ∧ n%100=96)) → digitProductSum n<n
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro a b c d n lo hi h
  rcases h with q | q | q | q | q
  · exact a n lo hi q
  · exact b n lo hi q
  · exact c n lo hi q
  · exact d n lo hi (Or.inl q)
  · exact d n lo hi (Or.inr q)
end OMA.R_oeis_a093811_R2_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
