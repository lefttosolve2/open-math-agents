import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R3
-- Credit: @alecsadl3r-eng

open EuclideanGeometry
open scoped Classical

namespace W3Aux

lemma card_filter_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 := h.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset] at h2
  exact h2

theorem anchored_lines (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²))
    (h4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card := by
  rw [← Finset.card_product]
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (s := B ×ˢ T) (f := fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2]))
  intro L hL
  rw [Finset.mem_filter] at hL
  obtain ⟨hL4, b, hb, hbL⟩ := hL
  have hc := card_filter_four (h4 L hL4)
  obtain ⟨t, ht, htb⟩ := Finset.exists_mem_ne (s := T.filter (fun p => p ∈ L)) (by omega) b
  rw [Finset.mem_filter] at ht
  rw [Finset.mem_image]
  refine ⟨(b, t), Finset.mem_product.mpr ⟨hb, ht.1⟩, ?_⟩
  rcases (h4 L hL4).1 with ⟨x, _, y, _, _, rfl⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hbL ht.2 (Ne.symm htb)

end W3Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro T B L4 h
  exact W3Aux.anchored_lines T B L4 h
