import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3
import Mathlib

namespace E101W46453H3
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

end E101W46453H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3.H3 := by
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
  refine ⟨?_, ?_⟩
  · simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hL4 : ∀ L ∈ A, (∑ p ∈ S, if p ∈ L then 1 else 0) = 4 := by
      intro L hL
      have h := hcard4 L hL
      rwa [Finset.card_filter] at h
    rw [Finset.sum_congr rfl hL4, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hpS
    let Ap := A.filter (fun L => p ∈ L)
    let G : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun L => (S.filter (fun q => q ∈ L)).erase p
    have hG3 : ∀ L ∈ Ap, (G L).card = 3 := by
      intro L hL
      dsimp [G]
      have hp_mem : p ∈ S.filter (fun q => q ∈ L) :=
        Finset.mem_filter.mpr ⟨hpS, (Finset.mem_filter.mp hL).2⟩
      rw [Finset.card_erase_of_mem hp_mem, hcard4 L (Finset.mem_filter.mp hL).1]
    have hsum : 3 * Ap.card = ∑ L ∈ Ap, (G L).card := by
      rw [Finset.sum_congr rfl hG3, Finset.sum_const, smul_eq_mul, mul_comm]
    change 3 * Ap.card ≤ S.card - 1
    rw [hsum, ← Finset.card_erase_of_mem hpS, ← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun L _ =>
        Finset.erase_subset_erase p (Finset.filter_subset _ _))
    · intro L1 hL1 L2 hL2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [G, Ap, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hq1 hq2 hL1 hL2
      have e1 := E101W46453H3.line_eq_of_mem_lwp4 (hA L1 hL1.1) hL1.2 hq1.2.2 hq1.1.symm
      have e2 := E101W46453H3.line_eq_of_mem_lwp4 (hA L2 hL2.1) hL2.2 hq2.2.2 hq2.1.symm
      exact hne (e1.symm.trans e2)
