import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      let S := (p ^ n.factorization p + 1).primeFactors.erase 2
      let ord := fun q : ℕ => orderOf (p : ZMod q)
      (S.image ord).card ≤ D

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      let S := (p ^ n.factorization p + 1).primeFactors.erase 2
      let ord := fun q : ℕ => orderOf (p : ZMod q)
      ∀ d : ℕ, (S.filter fun q => ord q = d).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨D * M, ?_⟩
  intro n hn hk p hp
  let S := (p ^ n.factorization p + 1).primeFactors.erase 2
  let ord := fun q : ℕ => orderOf (p : ZMod q)
  calc
    S.card = ∑ d ∈ S.image ord, (S.filter fun q => ord q = d).card := by
      exact Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _d ∈ S.image ord, M := Finset.sum_le_sum fun d _ => hM n hn hk p hp d
    _ = (S.image ord).card * M := by simp
    _ ≤ D * M := Nat.mul_le_mul_right M (hD n hn hk p hp)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1
