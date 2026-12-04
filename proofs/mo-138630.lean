import OMAStatements.S_mo_138630
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x h0 h1
  have hu : u ≠ 0 := h0.ne'
  have hu1 : 1 - u ≠ 0 := (by linarith : (0 : ℝ) < 1 - u).ne'
  refine ⟨?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
