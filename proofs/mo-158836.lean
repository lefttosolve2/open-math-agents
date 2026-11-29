import OMAStatements.S_mo_158836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  rw [Algebra.trace_self_apply, Algebra.trace_self_apply]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, zero_pow hk.ne'⟩
