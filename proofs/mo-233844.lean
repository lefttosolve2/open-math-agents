import OMAStatements.S_mo_233844

open OMA.S_mo_233844

instance (v w : Fin 4) : Decidable (independentPair v w) := by
  unfold independentPair; infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_233844.main := by decide
