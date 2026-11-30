import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1

-- Bound the number of distinct prime-power components in the selected family.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 128 →
    ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ^ 2 ∣ n → n.primeFactors.card ≤ k

-- With boundedly many components the product of the abundancy factors
-- forces only finitely many possible unitary perfect numbers.
def H2 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1.H2 := by
  classical
  intro count finite p hp hodd hsmall
  obtain ⟨k, hk⟩ := count p hp hodd hsmall
  let S := (finite k).toFinset
  refine ⟨S.sup (padicValNat 2), ?_⟩
  intro n hn hdvd
  have hmem : n ∈ S := (finite k).mem_toFinset.mpr ⟨hn, hk n hn hdvd⟩
  exact Finset.le_sup hmem

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1
