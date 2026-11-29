import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3
import Mathlib

namespace OMAProof60796H1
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

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H1 := by
  intro S _ A hA L hL
  exact card4 (hA L hL)

end OMAProof60796H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H1 := OMAProof60796H1.main
