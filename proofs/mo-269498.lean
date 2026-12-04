import OMAStatements.S_mo_269498
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_269498.main := by
  refine ⟨by simp, ?_, fun n => orderOf_one⟩
  rw [Matrix.trace_one]; simp
