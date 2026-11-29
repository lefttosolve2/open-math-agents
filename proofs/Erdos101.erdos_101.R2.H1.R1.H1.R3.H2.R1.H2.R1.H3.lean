import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1
import Mathlib

namespace OMAProof59850H3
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

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.H3 := by
  intro S A hA L₁ h1 L₂ h2 hne
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  simp only [Finset.mem_inter, Finset.mem_filter] at hx hy
  exact hne (same_line (hA L₁ h1) (hA L₂ h2) hx.1.2 hy.1.2 hx.2.2 hy.2.2 hxy)

end OMAProof59850H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.H3 := OMAProof59850H3.main
