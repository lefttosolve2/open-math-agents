import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H3.R3 of step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H3
-- Credit: @beyinbedavaya

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R3
/-- Case `ω(n) = 5`: 2-adic valuation is bounded for unitary perfect numbers with 5 prime factors. -/
def H1 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 5 →
    padicValNat 2 n ≤ A₁

/-- Case `ω(n) ≥ 6`: 2-adic valuation is bounded for unitary perfect numbers with at least 6 prime factors. -/
def H2 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2 hc hcard
  obtain ⟨A₁, hA₁⟩ := h1 hc hcard
  obtain ⟨A₂, hA₂⟩ := h2 hc hcard
  refine ⟨max A₁ A₂, fun n hn h5 ↦ ?_⟩
  rcases eq_or_lt_of_le h5 with h_eq | h_gt
  · exact le_trans (hA₁ n hn h_eq.symm) (le_max_left A₁ A₂)
  · exact le_trans (hA₂ n hn (Nat.succ_le_of_lt h_gt)) (le_max_right A₁ A₂)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R3
