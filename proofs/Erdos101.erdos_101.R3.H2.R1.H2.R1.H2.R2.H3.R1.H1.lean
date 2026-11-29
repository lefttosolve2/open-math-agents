import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1.H1
  intro U B _ hU
  have hch : ∀ p ∈ U, ∃ w : Fin 4 → ℝ², (∀ j, w j ∈ B) ∧ line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧
      p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3] := hU
  choose! f hf using hch
  have hinj : Set.InjOn f ↑U := by
    intro p hp q hq hpq
    by_contra hne
    obtain ⟨-, hL, hp1, hp2⟩ := hf p hp
    obtain ⟨-, -, hq1, hq2⟩ := hf q hq
    rw [← hpq] at hq1 hq2
    have e1 : line[ℝ, p, q] = line[ℝ, f p 0, f p 1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hne
    have e2 : line[ℝ, p, q] = line[ℝ, f p 2, f p 3] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hne
    exact hL (e1.symm.trans e2)
  calc U.card = (U.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.piFinset (fun _ : Fin 4 => B)).card := by
        apply Finset.card_le_card
        intro w hw
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
        exact Fintype.mem_piFinset.mpr (hf p hp).1
    _ = B.card ^ 4 := by simp [Fintype.card_piFinset]

end ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1.H1 := ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1_H1.leaf
