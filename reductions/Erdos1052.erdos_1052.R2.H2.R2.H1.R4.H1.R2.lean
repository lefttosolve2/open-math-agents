import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R4.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R4.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R2

def H1 : Prop :=
  ∀ (c : ℕ) (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) →
    ∀ p r : ℕ, Nat.Prime p → Nat.Prime r → ¬p ∣ c → ¬r ∣ c →
    p*r ∣ c * ∏ q ∈ S, q → p ∈ S ∧ r ∈ S ∧ p ≠ r

def H2 : Prop :=
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q →
    ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p ∣ 2^a+1 → r ∣ 2^a+1 → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4.H1 := by
  intro support bound c hc hpower
  obtain ⟨B, hb⟩ := bound c hc hpower
  refine ⟨max c B, ?_⟩
  intro a S b u ha hs hsub hprime heq hbudget p r hp hr hpair
  have hcpos : 0 < c := by
    obtain ⟨k, hk⟩ := hc
    omega
  by_cases hpc : p ∣ c
  · exact (min_le_left p r).trans ((Nat.le_of_dvd hcpos hpc).trans (le_max_left _ _))
  by_cases hrc : r ∣ c
  · exact (min_le_right p r).trans ((Nat.le_of_dvd hcpos hrc).trans (le_max_left _ _))
  have hd := hpair.trans ((dvd_mul_right (2^a+1) _).trans hbudget)
  obtain ⟨hps, hrs, hne⟩ := support c S (fun q hq => (hprime q hq).1) p r hp hr hpc hrc hd
  exact (hb a S ha hs hsub hprime heq hbudget p hps r hrs hne
    ((dvd_mul_right p r).trans hpair) ((dvd_mul_left r p).trans hpair)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R2
