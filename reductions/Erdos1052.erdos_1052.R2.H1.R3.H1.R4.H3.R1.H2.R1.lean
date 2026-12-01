import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R1

open Finset
open scoped Classical

-- Count the distinct full orders through their half-orders.
def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let E := fun (p r : ℕ) =>
      r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p
    4 ≤ S.card → (R.filter (fun q => ∃ p ∈ R, E p q)).card ≤ B →
    ∀ r ∈ R, B < n.factorization r → ∀ T ⊆ R,
      (∀ p ∈ T, E p r ∧ ∀ q ∈ R, ¬ E q p) →
      (T.image (fun p => n.factorization p)).card ≤ C

-- At one fixed order the contributors are prime lifts of primitive roots
-- of that order modulo the recipient.
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let E := fun (p r : ℕ) =>
      r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p
    4 ≤ S.card → (R.filter (fun q => ∃ p ∈ R, E p q)).card ≤ B →
    ∀ r ∈ R, B < n.factorization r → ∀ d : ℕ, ∀ U ⊆ R,
      (∀ p ∈ U, n.factorization p = d ∧ r ∣ p ^ d + 1 ∧
        orderOf (p : ZMod r) = 2 * d ∧ ∀ q ∈ R, ¬ E q p) → U.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1.H2 := by
  classical
  intro orders lifts B
  obtain ⟨A, hA⟩ := orders B
  obtain ⟨K, hK⟩ := lifts B
  refine ⟨K * A, ?_⟩
  intro n hn
  dsimp only
  intro four hits r hr high T sub sources
  let f := fun p : ℕ => n.factorization p
  have ha := hA n hn four hits r hr high T sub sources
  refine (Finset.card_le_mul_card_image (f := f) T K ?_).trans (Nat.mul_le_mul_left K ha)
  intro d _
  apply hK n hn four hits r hr high d
  · exact (Finset.filter_subset _ _).trans sub
  · intro p hp
    obtain ⟨hpT, hd⟩ := Finset.mem_filter.mp hp
    change n.factorization p = d at hd
    obtain ⟨⟨div, ord⟩, source⟩ := sources p hpT
    subst d
    exact ⟨rfl, div, ord, source⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1_H2_R1
