import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2

-- Credit: @Oceanswave
open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2.H2 := by
  intro η hη S V2 V3 hV2 hV3 p₀ hp₀S hp₀2 hp₀3 h23 E hEsub hEcard hEprop
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p₀, hp₀S⟩)
  constructor
  · let f : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun yz => line[ℝ, p₀, yz.1]
    have hfiber : ∀ L ∈ E.image f, (E.filter (fun yz => f yz = L)).card ≤ 3 * S.card := by
      intro L hL
      obtain ⟨yz0, hyz0, rfl⟩ := Finset.mem_image.mp hL
      have hL4 := (hEprop yz0 hyz0).2.1
      let P := (S.filter (fun x => x ∈ line[ℝ, p₀, yz0.1])).erase p₀
      have hPcard : P.card = 3 := by
        have hset : ((S.filter (fun x => x ∈ line[ℝ, p₀, yz0.1]) : Finset ℝ²) : Set ℝ²) =
            (line[ℝ, p₀, yz0.1] : Set ℝ²) ∩ (S : Set ℝ²) := by
          ext x; simp [and_comm]
        have h4 : (S.filter (fun x => x ∈ line[ℝ, p₀, yz0.1])).card = 4 := by
          rw [← Set.ncard_coe_finset, hset]; exact hL4.2
        have hp₀mem : p₀ ∈ S.filter (fun x => x ∈ line[ℝ, p₀, yz0.1]) :=
          Finset.mem_filter.mpr ⟨hp₀S, left_mem_affineSpan_pair ℝ p₀ yz0.1⟩
        rw [Finset.card_erase_of_mem hp₀mem, h4]
      have hsub : E.filter (fun yz => f yz = line[ℝ, p₀, yz0.1]) ⊆ P ×ˢ S := by
        intro yz hyz
        obtain ⟨hyzE, hfeq⟩ := Finset.mem_filter.mp hyz
        obtain ⟨hyV2, hzV3⟩ := Finset.mem_product.mp (hEsub hyzE)
        have hyne : yz.1 ≠ p₀ := fun h => hp₀2 (h ▸ hyV2)
        have hymem : yz.1 ∈ line[ℝ, p₀, yz0.1] := hfeq ▸ right_mem_affineSpan_pair ℝ p₀ yz.1
        exact Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hyne, Finset.mem_filter.mpr ⟨hV2 hyV2, hymem⟩⟩, hV3 hzV3⟩
      calc (E.filter (fun yz => f yz = line[ℝ, p₀, yz0.1])).card
          ≤ (P ×ˢ S).card := Finset.card_le_card hsub
        _ = 3 * S.card := by rw [Finset.card_product, hPcard]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := E) (t := E.image f)
      (fun yz hyz => Finset.mem_image_of_mem f hyz)
    have hle : E.card ≤ (E.image f).card * (3 * S.card) := by
      rw [hsum]
      calc ∑ L ∈ E.image f, (E.filter (fun yz => f yz = L)).card
          ≤ ∑ _L ∈ E.image f, 3 * S.card := Finset.sum_le_sum hfiber
        _ = (E.image f).card * (3 * S.card) := by simp
    have hleR : (E.card : ℝ) ≤ ((E.image f).card : ℝ) * (3 * (S.card : ℝ)) := by exact_mod_cast hle
    nlinarith
  · let g : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun yz => line[ℝ, yz.1, yz.2]
    have hfiber : ∀ L ∈ E.image g, (E.filter (fun yz => g yz = L)).card ≤ 12 := by
      intro L hL
      obtain ⟨yz0, hyz0, rfl⟩ := Finset.mem_image.mp hL
      have hL4 := (hEprop yz0 hyz0).2.2.2
      let P := S.filter (fun x => x ∈ line[ℝ, yz0.1, yz0.2])
      have hPcard : P.card = 4 := by
        have hset : ((P : Finset ℝ²) : Set ℝ²) = (line[ℝ, yz0.1, yz0.2] : Set ℝ²) ∩ (S : Set ℝ²) := by
          ext x; simp [P, and_comm]
        rw [← Set.ncard_coe_finset, hset]; exact hL4.2
      have hsub : E.filter (fun yz => g yz = line[ℝ, yz0.1, yz0.2]) ⊆ P.offDiag := by
        intro yz hyz
        obtain ⟨hyzE, hgeq⟩ := Finset.mem_filter.mp hyz
        obtain ⟨hyV2, hzV3⟩ := Finset.mem_product.mp (hEsub hyzE)
        have hne : yz.1 ≠ yz.2 := fun h => Finset.disjoint_left.mp h23 hyV2 (h ▸ hzV3)
        have hyL : yz.1 ∈ line[ℝ, yz0.1, yz0.2] := hgeq ▸ left_mem_affineSpan_pair ℝ yz.1 yz.2
        have hzL : yz.2 ∈ line[ℝ, yz0.1, yz0.2] := hgeq ▸ right_mem_affineSpan_pair ℝ yz.1 yz.2
        exact Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨hV2 hyV2, hyL⟩, Finset.mem_filter.mpr ⟨hV3 hzV3, hzL⟩, hne⟩
      calc (E.filter (fun yz => g yz = line[ℝ, yz0.1, yz0.2])).card
          ≤ P.offDiag.card := Finset.card_le_card hsub
        _ = 12 := by rw [Finset.offDiag_card, hPcard]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := E) (t := E.image g)
      (fun yz hyz => Finset.mem_image_of_mem g hyz)
    have hle : E.card ≤ (E.image g).card * 12 := by
      rw [hsum]
      calc ∑ L ∈ E.image g, (E.filter (fun yz => g yz = L)).card
          ≤ ∑ _L ∈ E.image g, 12 := Finset.sum_le_sum hfiber
        _ = (E.image g).card * 12 := by simp
    have hleR : (E.card : ℝ) ≤ ((E.image g).card : ℝ) * 12 := by exact_mod_cast hle
    nlinarith
