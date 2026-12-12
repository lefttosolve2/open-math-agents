import OMAStatements.S_mo_442447
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_442447.main := by
  try unfold OMA.S_mo_442447.P OMA.S_mo_442447.upS OMA.S_mo_442447.downS OMA.S_mo_442447.IsLower OMA.S_mo_442447.Pbar
  decide +kernel
