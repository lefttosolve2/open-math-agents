import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R2_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let E := fun (p r : ℕ) =>
      r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p
    4 ≤ S.card → (R.filter (fun q => ∃ p ∈ R, E p q)).card ≤ B →
    ∀ r ∈ R, B < n.factorization r → ∀ T ⊆ R,
      (∀ p ∈ T, E p r ∧ ∀ q ∈ R, ¬ E q p) →
      (T.image (fun p => (n.factorization p).factorization 2)).card ≤ C

def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let E := fun (p r : ℕ) =>
      r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p
    4 ≤ S.card → (R.filter (fun q => ∃ p ∈ R, E p q)).card ≤ B →
    ∀ r ∈ R, B < n.factorization r → ∀ T ⊆ R,
      (∀ p ∈ T, E p r ∧ ∀ q ∈ R, ¬ E q p) →
      (T.image (fun p => ordCompl[2] (n.factorization p))).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R2.H1 := by
  classical
  intro depths oddParts B
  obtain ⟨A, ha⟩ := depths B
  obtain ⟨D, hd⟩ := oddParts B
  refine ⟨A * D, ?_⟩
  intro n hn
  dsimp only
  intro four hits r hr high T sub sources
  specialize ha n hn four hits r hr high T sub sources
  specialize hd n hn four hits r hr high T sub sources
  let V := T.image fun p => (n.factorization p).factorization 2
  let U := T.image fun p => ordCompl[2] (n.factorization p)
  let recover := fun x : ℕ × ℕ => 2 ^ x.1 * x.2
  have cover : T.image (fun p => n.factorization p) ⊆ (V ×ˢ U).image recover := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    refine mem_image.mpr ⟨(_, _), mem_product.mpr
      ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩, ?_⟩
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ (V ×ˢ U).card := card_image_le
    _ = V.card * U.card := card_product _ _
    _ ≤ A * D := Nat.mul_le_mul ha hd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R2_H1_R1
