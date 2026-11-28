import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3
import Mathlib

namespace E101W46453H1
open EuclideanGeometry

lemma line_eq_of_mem_lwp4 {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 S)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hfinL : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hfinab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact hfinab.trans hfinL.symm

end E101W46453H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3.H1 := by
  classical
  intro S A hA
  have hcard4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hnc := (hA L hL).2
    have hset : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = (L : Set _) ∩ (S : Set _) := by
      ext x; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact hnc
  let F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := by
    intro L hL
    dsimp [F]
    rw [Finset.offDiag_card, hcard4 L hL]
  have hsum : 12 * A.card = ∑ L ∈ A, (F L).card := by
    rw [Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum, ← Finset.offDiag_card, ← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun L _ =>
      Finset.offDiag_mono (Finset.filter_subset _ _))
  · intro L1 hL1 L2 hL2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ hpq1 hpq2
    simp only [F, Finset.mem_offDiag, Finset.mem_filter] at hpq1 hpq2
    have e1 := E101W46453H1.line_eq_of_mem_lwp4 (hA L1 hL1) hpq1.1.2 hpq1.2.1.2 hpq1.2.2
    have e2 := E101W46453H1.line_eq_of_mem_lwp4 (hA L2 hL2) hpq2.1.2 hpq2.2.1.2 hpq2.2.2
    exact hne (e1.symm.trans e2)
