import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3
-- Credit: @heftystepon123-bit

open scoped Classical in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3.H1 := by
  intro T B L4 hL4
  have hsub : L4.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆ (B ×ˢ T).image (fun p => line[ℝ, p.1, p.2]) := by
    intro L hL
    obtain ⟨hLA, b, hbB, hbL⟩ := mem_filter.mp hL
    have hset : ((T.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext x; simp [and_comm]
    have h4 : (T.filter (· ∈ L)).card = 4 := by
      have h := (hL4 L hLA).2; rwa [← hset, Set.ncard_coe_finset] at h
    have hlt : 1 < (T.filter (· ∈ L)).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hlt
    obtain ⟨t, htL, htb⟩ : ∃ t ∈ T.filter (· ∈ L), t ≠ b :=
      if hxb : x = b then ⟨y, hy, hxb ▸ hxy.symm⟩ else ⟨x, hx, hxb⟩
    obtain ⟨htT, htmem⟩ := mem_filter.mp htL
    obtain ⟨a, _, c, _, _, e⟩ := (hL4 L hLA).1
    subst e
    exact mem_image.mpr ⟨(b, t), mem_product.mpr ⟨hbB, htT⟩,
      affineSpan_pair_eq_of_mem_of_mem_of_ne hbL htmem htb.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_product]))
