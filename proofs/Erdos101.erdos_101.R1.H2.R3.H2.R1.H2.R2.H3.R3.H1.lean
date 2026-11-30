import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R2_H3_R3
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

namespace OMA.PencilHelpers

theorem four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem line_thru {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [hcol.affineSpan_eq_of_ne (by simp) (by simp) hne,
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hab]

end OMA.PencilHelpers

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R2_H3_R3.H1 := by
  intro S _ A hA p hpS
  let Ap := A.filter (fun L => p ∈ L)
  let T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hT : ∀ L ∈ Ap, (T L).card = 3 := by
    intro L hL
    have hpL : p ∈ S.filter (fun q => q ∈ L) :=
      Finset.mem_filter.mpr ⟨hpS, (Finset.mem_filter.mp hL).2⟩
    simp only [T]
    rw [Finset.card_erase_of_mem hpL, OMA.PencilHelpers.four_pts (hA L (Finset.mem_filter.mp hL).1)]
  have hdisj : ∀ L ∈ Ap, ∀ L' ∈ Ap, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq1 hq2
    exact hne ((OMA.PencilHelpers.line_thru (hA L (Finset.mem_filter.mp hL).1)
        (Finset.mem_filter.mp hL).2 hq1.2.2 hq1.1.symm).symm.trans
      (OMA.PencilHelpers.line_thru (hA L' (Finset.mem_filter.mp hL').1)
        (Finset.mem_filter.mp hL').2 hq2.2.2 hq2.1.symm))
  have hsub : Ap.biUnion T ⊆ S.erase p := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨L, _, hq⟩ := hq
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hpS] at hcard
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
  change 3 * Ap.card + 1 ≤ S.card
  omega
