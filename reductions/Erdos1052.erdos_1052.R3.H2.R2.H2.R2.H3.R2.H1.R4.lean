import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R4 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R4

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ n.factorization 2 + 2

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H1 := by
  intro hcount hbound _ _ _
  obtain ⟨A, hA⟩ := hbound
  refine ⟨A + 2, ?_⟩
  intro n hn
  exact (hcount n hn).trans (Nat.add_le_add_right (hA n hn) 2)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R4
