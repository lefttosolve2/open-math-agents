import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1.H2 := by
  classical
  intro α S c K m hS hmass
  let size := fun a : α => (S.filter (fun b => c b = c a)).card
  obtain ⟨a, _, hmax⟩ := S.exists_max_image size hS
  refine ⟨c a, ?_⟩
  have hsum : ∑ b ∈ S, size b ≤ S.card * size a := by
    simpa using (Finset.sum_le_sum hmax :
      ∑ b ∈ S, size b ≤ ∑ _b ∈ S, size a)
  have h := hmass.trans (Nat.mul_le_mul_left K hsum)
  rw [Nat.mul_left_comm K S.card] at h
  exact Nat.le_of_mul_le_mul_left h (Finset.card_pos.mpr hS)
