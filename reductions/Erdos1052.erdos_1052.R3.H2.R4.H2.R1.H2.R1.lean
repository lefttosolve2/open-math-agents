import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p e : ℕ, Odd p →
    (1 + p ^ e).factorization 2 = if Odd e then (p + 1).factorization 2 else 1

def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 8 = 7 → Odd (n.factorization p) → ¬ 2 ^ k ∣ p + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1.H2 := by
  rintro hval ⟨k, hk⟩
  refine ⟨max 1 k, ?_⟩
  intro n hn p hp h7
  have hodd : Odd p := ⟨p / 2, by omega⟩
  rw [hval p _ hodd]
  split_ifs with he
  · have hlt : (p + 1).factorization 2 < k := by
      by_contra! h
      exact hk n hn p hp h7 he ((Nat.pow_dvd_pow 2 h).trans (Nat.ordProj_dvd _ _))
    exact hlt.le.trans (le_max_right _ _)
  · exact le_max_left _ _

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1
