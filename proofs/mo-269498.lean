import OMAStatements.S_mo_269498
import Mathlib

-- The identity matrix has determinant 1, trace 2 in size 2, and order 1.

theorem OMA.solution : type_of% @OMA.S_mo_269498.main := by
  refine ⟨Matrix.det_one, ?_, fun n => orderOf_one⟩
  simp [Matrix.trace_one]
