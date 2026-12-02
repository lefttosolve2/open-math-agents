import OMAStatements.S_mo_419680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419680.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (Equiv.addLeft x).bijective
  · intro x
    rw [← Finite.injective_iff_bijective]
    revert x
    decide
  · decide
