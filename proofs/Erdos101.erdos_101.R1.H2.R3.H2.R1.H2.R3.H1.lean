import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3.H1
-- Credit: @dogaozden

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3.H1 := by
  classical
  intro T B L4 hL
  calc (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card
      ≤ ((B ×ˢ T).image (fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2])).card := by
        apply Finset.card_le_card
        intro L hLm
        obtain ⟨hLA, b, hb, hbL⟩ := Finset.mem_filter.mp hLm
        have h4 := OMA.R_Erdos101_erdos_101_R1.four_points (hL L hLA)
        have hne : ((T.filter (fun p => p ∈ L)).erase b).Nonempty := by
          rw [← Finset.card_pos]
          have := Finset.pred_card_le_card_erase (s := T.filter (fun p => p ∈ L)) (a := b)
          omega
        obtain ⟨t, ht⟩ := hne
        obtain ⟨htb, htm⟩ := Finset.mem_erase.mp ht
        obtain ⟨htT, htL⟩ := Finset.mem_filter.mp htm
        refine Finset.mem_image.mpr ⟨(b, t), Finset.mem_product.mpr ⟨hb, htT⟩, ?_⟩
        exact OMA.R_Erdos101_erdos_101_R1.line_through (hL L hLA) hbL htL (Ne.symm htb)
    _ ≤ (B ×ˢ T).card := Finset.card_image_le
    _ = B.card * T.card := Finset.card_product _ _
