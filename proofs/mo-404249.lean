import OMAStatements.S_mo_404249

open OMA.S_mo_404249

theorem OMA.solution : type_of% @OMA.S_mo_404249.main := by
  have t1 : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 := by decide +kernel
  have t2 : commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 88 := by decide +kernel
  have t3 : Fintype.card (Function.End (Fin 2)) = 4 := by decide +kernel
  have t4 : commutingPairs (Function.End (Fin 2)) = 10 := by decide +kernel
  have t5 : Fintype.card (Function.End (Fin 3)) = 27 := by decide +kernel
  have t6 : commutingPairs (Function.End (Fin 3)) = 141 := by decide +kernel
  rw [t1, t2, t3, t4, t5, t6]
  decide
