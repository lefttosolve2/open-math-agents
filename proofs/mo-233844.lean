import OMAStatements.S_mo_233844
import Mathlib

namespace FC233844
open OMA.S_mo_233844

instance decIP (v w : Fin 4) : Decidable (independentPair v w) := by
  unfold independentPair; infer_instance

end FC233844

open OMA.S_mo_233844 FC233844 in
theorem OMA.solution : type_of% @OMA.S_mo_233844.main := by
  decide
