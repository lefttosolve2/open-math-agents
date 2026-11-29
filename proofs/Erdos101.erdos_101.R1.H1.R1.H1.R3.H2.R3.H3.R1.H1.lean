import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R1
-- Credit: @joffewilliam

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1.H1 := by
  intro X Y B hB
  have hsub : B ⊆ (X ×ˢ Y).image (fun z => line[ℝ, z.1, z.2]) := by
    intro L hL
    obtain ⟨x, hx, y, hy, rfl⟩ := hB L hL
    exact Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product]
