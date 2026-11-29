import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ m a d : ℕ, ¬ 3 ∣ m → 0 < d →
    2 * m = (3 ^ a + 1) * d →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 3 ^ a * d →
    ∀ p ∈ m.primeFactors, 3 ∣ 1 + p ^ m.factorization p →
      (p + 1).factorization 3 ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ m a d : ℕ, ¬ 3 ∣ m → 0 < d →
    2 * m = (3 ^ a + 1) * d →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 3 ^ a * d →
    ∀ p ∈ m.primeFactors, 3 ∣ 1 + p ^ m.factorization p →
      (m.factorization p).factorization 3 ≤ B

def H3 : Prop :=
  ∀ p e : ℕ, 0 < e → 3 ∣ 1 + p ^ e →
    (1 + p ^ e).factorization 3 ≤ (p + 1).factorization 3 + e.factorization 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨B, hb⟩ ⟨C, hc⟩ liftBound
  refine ⟨B + C, ?_⟩
  intro m a d hm hd he hs p hp
  by_cases h : 3 ∣ 1 + p ^ m.factorization p
  · have hpos : 0 < m.factorization p := by
      by_contra! hz
      have hz' : m.factorization p = 0 := by omega
      simp [hz'] at h
    exact (liftBound p _ hpos h).trans (Nat.add_le_add
      (hb m a d hm hd he hs p hp h) (hc m a d hm hd he hs p hp h))
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2_H2_R1
