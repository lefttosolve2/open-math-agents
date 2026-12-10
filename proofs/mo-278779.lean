import OMAStatements.S_mo_278779
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  refine ⟨fun E _ _ x y a h => h a, ?_⟩
  intro a ha
  refine ⟨((1:ℝ), (0:ℝ)), (1 / a, 3 / a), ?_, ?_⟩
  · have e1 : a • ((1 / a, 3 / a) : ℝ × ℝ) = ((1:ℝ), (3:ℝ)) := by
      ext <;> simp <;> field_simp
    rw [e1]
    simp [Prod.norm_def]
    norm_num
  · intro h
    have h1 := h (a / 10)
    have e1 : (a / 10) • ((1 / a, 3 / a) : ℝ × ℝ) = ((1/10:ℝ), (3/10:ℝ)) := by
      ext <;> simp <;> field_simp
    rw [e1] at h1
    simp [Prod.norm_def] at h1
    norm_num [abs_of_pos] at h1
