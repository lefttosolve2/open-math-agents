import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R2_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let E := fun (p r : ℕ) =>
      r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p
    4 ≤ S.card → (R.filter (fun q => ∃ p ∈ R, E p q)).card ≤ B →
    ∀ r ∈ R, B < n.factorization r → ∀ d : ℕ, ∀ U ⊆ R,
      (∀ p ∈ U, n.factorization p = d ∧ r ∣ p ^ d + 1 ∧
        orderOf (p : ZMod r) = 2 * d ∧ ∀ q ∈ R, ¬ E q p) →
      (U.image (fun p => p % r)).card ≤ C

def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let E := fun (p r : ℕ) =>
      r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p
    4 ≤ S.card → (R.filter (fun q => ∃ p ∈ R, E p q)).card ≤ B →
    ∀ r ∈ R, B < n.factorization r → ∀ d : ℕ, ∀ U ⊆ R,
      (∀ p ∈ U, n.factorization p = d ∧ r ∣ p ^ d + 1 ∧
        orderOf (p : ZMod r) = 2 * d ∧ ∀ q ∈ R, ¬ E q p) →
      ∀ a : ℕ, (∀ p ∈ U, p % r = a) → U.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R2.H2 := by
  classical
  intro residues multiplicities B
  obtain ⟨A, hA⟩ := residues B
  obtain ⟨K, hK⟩ := multiplicities B
  refine ⟨K * A, ?_⟩
  intro n hn
  dsimp only
  intro four hits r hr high d U sub sources
  have ha := hA n hn four hits r hr high d U sub sources
  apply (Finset.card_le_mul_card_image (f := fun p => p % r) U K ?_).trans
    (Nat.mul_le_mul_left K ha)
  intro a _
  apply hK n hn four hits r hr high d
  · exact (Finset.filter_subset _ _).trans sub
  · intro p hp
    exact sources p (Finset.mem_filter.mp hp).1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R2_H2_R1
