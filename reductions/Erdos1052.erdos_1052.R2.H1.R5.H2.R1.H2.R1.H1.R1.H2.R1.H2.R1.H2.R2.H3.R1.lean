import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H3_R1

-- An exact order gives a cyclotomic root whose index is prime to the characteristic.
def H1 : Prop :=
  ∀ p x : ℕ, p.Prime →
    let d := orderOf (x : ZMod p)
    2 < d → d ∣ p - 1 ∧ (Polynomial.cyclotomic d (ZMod p)).eval (x : ZMod p) = 0

-- Bound the characteristics where both selected cyclotomic evaluations vanish.
def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, r ≠ q →
      ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∀ i j : ℕ, 2 < i → i ∣ 2 * n.factorization q → ¬ i ∣ n.factorization q →
      2 < j → j ∣ 2 * n.factorization r → ¬ j ∣ n.factorization r →
      i ∣ p - 1 → j ∣ p - 1 →
      (Polynomial.cyclotomic i (ZMod p)).eval (q : ZMod p) = 0 →
      (Polynomial.cyclotomic j (ZMod p)).eval (r : ZMod p) = 0 → p ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2.H3 := by
  rintro h ⟨P, hP⟩
  refine ⟨P, ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq r hr hne p hp hp2 a b c d e f
  obtain ⟨iq, zq⟩ := h p q hp a
  obtain ⟨ir, zr⟩ := h p r hp d
  exact hP n hn hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq r hr hne p hp hp2
    _ _ a b c d e f iq ir zq zr

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H3_R1
