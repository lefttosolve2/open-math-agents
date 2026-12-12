import OMAStatements.S_mo_238012
import Mathlib

/-!
# Proof of `mo-238012`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_238012.main := by
  decide +kernel
