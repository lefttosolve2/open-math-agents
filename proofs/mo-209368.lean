import OMAStatements.S_mo_209368
import Mathlib

open OMA.S_mo_209368

namespace OMA.P_mo_209368

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t6 : ∑ σ : Equiv.Perm (Fin 6), preserved σ = 2 * (6 - 1) * Nat.factorial (6 - 1) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t7 : ∑ σ : Equiv.Perm (Fin 7), preserved σ = 2 * (7 - 1) * Nat.factorial (7 - 1) := by
  rw [← (Equiv.Perm.decomposeFin (n := 6)).symm.sum_comp, Fintype.sum_prod_type]
  decide +kernel

end OMA.P_mo_209368

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n h1 h7
  interval_cases n
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact OMA.P_mo_209368.t6
  · exact OMA.P_mo_209368.t7
