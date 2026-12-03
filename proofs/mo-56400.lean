import OMAStatements.S_mo_56400
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  refine ⟨C + 1, by linarith, by simp, ?_⟩
  have hs : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr (by linarith)
  have h1 : C / (C + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  show C / (C + 1) * Real.sqrt (C + 1) < Real.sqrt (C + 1)
  nlinarith
