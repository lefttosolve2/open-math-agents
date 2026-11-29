import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R2.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1.H1
  intro T B hT
  have hch : ∀ p ∈ T \ B, ∃ w : ℝ² × ℝ² × ℝ² × ℝ², (w.1 ∈ B ∧ w.2.1 ∈ B ∧ w.2.2.1 ∈ B ∧ w.2.2.2 ∈ B) ∧
      line[ℝ, w.1, w.2.1] ≠ line[ℝ, w.2.2.1, w.2.2.2] ∧ p ∈ line[ℝ, w.1, w.2.1] ∧ p ∈ line[ℝ, w.2.2.1, w.2.2.2] := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, _, _, hne, hp1, hp2⟩ := hT p hp
    exact ⟨(a, b, c, d), ⟨ha, hb, hc, hd⟩, hne, hp1, hp2⟩
  choose! f hf using hch
  have hinj : Set.InjOn f ↑(T \ B) := by
    intro p hp q hq hpq
    by_contra hne
    obtain ⟨-, hL, hp1, hp2⟩ := hf p hp
    obtain ⟨-, -, hq1, hq2⟩ := hf q hq
    rw [← hpq] at hq1 hq2
    have e1 : line[ℝ, p, q] = line[ℝ, (f p).1, (f p).2.1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hne
    have e2 : line[ℝ, p, q] = line[ℝ, (f p).2.2.1, (f p).2.2.2] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hne
    exact hL (e1.symm.trans e2)
  calc (T \ B).card = ((T \ B).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (B ×ˢ B ×ˢ B ×ˢ B).card := by
        apply Finset.card_le_card
        intro w hw
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hf p hp
        simp only [Finset.mem_product]; exact ⟨h1, h2, h3, h4⟩
    _ = B.card ^ 4 := by simp only [Finset.card_product]; ring

end ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1.H1 := ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1_H1.leaf
