import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R3
-- Credit: @jaredwilder
-- H1 := ∀ a c : ℕ, ∀ S : Finset ℕ,     let b := 2 ^ a * c     let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)     0 < a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →     u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →     ∀ p ∈ S, ∀ l : ℕ, l.Prime → l ∣ ordCompl[2] (1 + p) →       l ∣ c ∨ (l ∈ S ∧ ¬ l ^ 2 ∣ 1 + p)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R3.H1 := by
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R3.h1_holds
