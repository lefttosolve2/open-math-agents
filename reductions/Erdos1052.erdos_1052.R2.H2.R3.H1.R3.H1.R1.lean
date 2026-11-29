import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1
-- Credit: @zangetsu787

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1

open scoped Classical

/-- The uniform ancestor bound, restricted to even exponents a = v2(n). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ∣ a →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧
        reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

/-- The uniform ancestor bound, restricted to odd exponents a = v2(n). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ¬ 2 ∣ a →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧
        reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H1 := by
  intro hEven hOdd
  intro c hcOdd hcpow
  obtain ⟨Ke, hKe⟩ := hEven c hcOdd hcpow
  obtain ⟨Ko, hKo⟩ := hOdd c hcOdd hcpow
  dsimp only at hKe hKo
  refine ⟨max Ke Ko, ?_⟩
  intro a S
  dsimp only
  by_cases hp : 2 ∣ a
  · intro ha5 hcard hsub hprime hbal
    have hb := hKe a S ha5 hcard hsub hprime hbal hp
    exact le_trans hb (Nat.le_max_left Ke Ko)
  · intro ha5 hcard hsub hprime hbal
    have hb := hKo a S ha5 hcard hsub hprime hbal hp
    exact le_trans hb (Nat.le_max_right Ke Ko)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1
