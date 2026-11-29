import OMAStatements.S_mo_457497
import Mathlib

namespace OMA.P457497

instance (s : Finset (Fin 2 → Bool)) : Decidable (OMA.S_mo_457497.valid s) := by
  unfold OMA.S_mo_457497.valid
  infer_instance

end OMA.P457497

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  decide +kernel
