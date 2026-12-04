import OMAStatements.S_mo_111344
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  have h : Matrix.det (A.transpose * A) = (Matrix.det A)^2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  refine ⟨h, ?_⟩
  rw [h]
  exact pow_ne_zero_iff (by norm_num)
