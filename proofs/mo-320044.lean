import OMAStatements.S_mo_320044
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  have hπ := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [integral_id]
    field_simp
    ring
  · rw [integral_pow]
    field_simp
    ring
