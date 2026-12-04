import OMAStatements.S_mo_337763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337763.main := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, fun h => ?_⟩
  have := congrArg (fun f => f (Equiv.swap 0 1) (MulAut.conj (Equiv.swap 1 2)) (Equiv.swap 0 1) (0 : Fin 3)) h
  revert this
  decide
