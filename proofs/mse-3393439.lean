import OMAStatements.S_mse_3393439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3393439.main := by
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨1, le_refl 1, by norm_num⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < x)]
    linarith
  · apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    · exact ⟨5, 1, le_refl 1, by norm_num⟩
    · rintro y ⟨x, hx, rfl⟩
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < x)]
      linarith
    · intro w hw
      have hw1 : 0 < w - 1 := by linarith
      have hne : w - 1 ≠ 0 := hw1.ne'
      have ht : 0 < 8 / (w - 1) := div_pos (by norm_num) hw1
      have hx : (w - 1) * (8 / (w - 1)) = 8 := by
        first | (field_simp; done) | (field_simp; ring)
      refine ⟨(4 + (8 / (w - 1) + 1)) / (8 / (w - 1) + 1), ⟨8 / (w - 1) + 1, by linarith, rfl⟩, ?_⟩
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
