import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3
import Mathlib

namespace E101W46447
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

end E101W46447

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3.H1 := by
  classical
  open EuclideanGeometry in
  intro T B L4 hL4
  have hsub : L4.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆
      (B ×ˢ T).image (fun bt => line[ℝ, bt.1, bt.2]) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hLL4, b, hbB, hbL⟩ := hL
    have hlwp := hL4 L hLL4
    have hT4 : (T.filter (fun t => t ∈ L)).card = 4 := by
      have hnc := hlwp.2
      have hset : ((T.filter (fun t => t ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) = (L : Set _) ∩ (T : Set _) := by
        ext x; simp [and_comm]
      rw [← Set.ncard_coe_finset, hset]
      exact hnc
    have hnot_sub : ¬ T.filter (fun t => t ∈ L) ⊆ ({b} : Finset _) := by
      intro hs
      have hle := Finset.card_le_card hs
      rw [hT4, Finset.card_singleton] at hle
      omega
    obtain ⟨t, ht_mem, htb⟩ := Finset.not_subset.mp hnot_sub
    rw [Finset.mem_filter] at ht_mem
    have hbt : b ≠ t := fun heq => htb (Finset.mem_singleton.mpr heq.symm)
    rw [Finset.mem_image]
    exact ⟨(b, t), Finset.mem_product.mpr ⟨hbB, ht_mem.1⟩,
      E101W46447.line_eq_of_mem_lwp4 hlwp hbL ht_mem.2 hbt⟩
  calc (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card
      ≤ ((B ×ˢ T).image (fun bt => line[ℝ, bt.1, bt.2])).card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ T).card := Finset.card_image_le
    _ = B.card * T.card := Finset.card_product B T
