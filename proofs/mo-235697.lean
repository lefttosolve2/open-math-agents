import OMAStatements.S_mo_235697
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num, by norm_num, fun c r h1 h2 => ?_, ?_, ?_, ?_, by norm_num⟩
  · obtain ⟨a1, a2⟩ := abs_le.mp h1
    obtain ⟨b1, b2⟩ := abs_le.mp h2
    linarith
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
