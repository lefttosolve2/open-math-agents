import OMAStatements.S_mo_419680
import Mathlib

-- Finite checks in ZMod 5 (the 5-cycle and its complement, the pentagram).

theorem OMA.solution : type_of% @OMA.S_mo_419680.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold Function.Bijective Function.Injective Function.Surjective
    revert x
    decide +kernel
  · intro x
    unfold Function.Bijective Function.Injective Function.Surjective
    revert x
    decide +kernel
  · decide +kernel
