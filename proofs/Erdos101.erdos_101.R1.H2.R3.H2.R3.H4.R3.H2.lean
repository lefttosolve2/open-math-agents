import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3
import Mathlib

namespace OMAProof60848H2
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

theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3.H2 := by
  intro S A hA L₁ h1 L₂ h2 hne
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  simp only [Finset.mem_inter, Finset.mem_filter] at hx hy
  exact hne (same_line (hA L₁ h1) (hA L₂ h2) hx.1.2 hy.1.2 hx.2.2 hy.2.2 hxy)

end OMAProof60848H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3.H2 := OMAProof60848H2.main
