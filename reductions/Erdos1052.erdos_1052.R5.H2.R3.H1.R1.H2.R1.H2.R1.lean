import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1

/-! Reduce exceptional prime completions to two bounds on prime support and exponents. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1_H2_R1

/-- Bound the support size for exceptional prime completions. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ m r : ℕ, r.Prime → 5 ≤ r → m.Coprime r →
    ¬ r ∣ 1 + 2 ^ m.factorization 2 →
    2 * padicValNat 2 m < r + 1 →
    (r + 1) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * m * r →
    m.primeFactors.card ≤ B

/-- For bounded support, the product of the reciprocal shifts, including
the shift at r, is two. At each fixed length Dickson's lemma bounds the
denominators since this product strictly decreases under strict coordinate growth. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ m r : ℕ, 0 < r → m.primeFactors.card ≤ B →
    (r + 1) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * m * r →
    padicValNat 2 m ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1.H2 := by
  rintro ⟨B, hb⟩ hfin
  obtain ⟨A, ha⟩ := hfin B
  refine ⟨A, ?_⟩
  intro m r p k hlarge hr hfive hc hp _ htwo hk hbal
  by_contra! hbad
  have hprod := Finset.mul_prod_erase m.primeFactors
    (fun q : ℕ => 1 + q ^ m.factorization q) hp
  have heq : (r + 1) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
      2 * m * r := by
    rw [← hprod, hk, ← hbal]
    ring
  exact (Nat.not_le_of_lt hlarge) (ha m r hr.pos (hb m r hr hfive hc htwo hbad heq) heq)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1_H2_R1
