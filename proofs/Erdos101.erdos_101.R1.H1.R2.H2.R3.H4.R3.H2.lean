import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3
import Mathlib

namespace OMAProof60796H2
open EuclideanGeometry
open scoped Classical

lemma same_line {S : Set ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) (hM : M ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M) (hne : p ≠ q) : L = M := by
  have h1 : line[ℝ, p, q] = L := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne
  have h2 : line[ℝ, p, q] = M := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hM
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqM hne
  exact h1.symm.trans h2

lemma card4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨_, h⟩ := hL
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe]; exact and_comm
  rw [← Set.ncard_coe_finset, he]
  exact h

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H2 := by
  intro S _ A hA
  have hdisj : ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
      Disjoint (S.filter (fun p => p ∈ L₁)).offDiag (S.filter (fun p => p ∈ L₂)).offDiag := by
    intro L₁ h1 L₂ h2 hne
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx1 hx2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hx1 hx2
    exact hne (same_line (hA L₁ h1) (hA L₂ h2) hx1.1.2 hx1.2.1.2 hx2.1.2 hx2.2.1.2 hx1.2.2)
  have hsub : A.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag) ⊆ S.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨L, _, ⟨h1, _⟩, ⟨h2, _⟩, h3⟩ := hx
    exact ⟨h1, h2, h3⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy), Finset.offDiag_card] at hcard
  have h12 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).offDiag.card = 12 := by
    intro L hL; rw [Finset.offDiag_card, card4 (hA L hL)]
  rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul] at hcard
  calc 12 * A.card = A.card * 12 := mul_comm _ _
    _ ≤ _ := hcard
    _ = _ := (Nat.mul_sub_one _ _).symm

end OMAProof60796H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H2 := OMAProof60796H2.main
