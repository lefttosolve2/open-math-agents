import OMAStatements.S_mo_499996

open OMA.S_mo_499996 Matrix
open scoped Kronecker

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_499996.main := by
  intro p _ F _ _ a b
  have hp : (p : F) = 0 := CharP.cast_eq_zero F p
  rw [map_add, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, hp, zero_smul, add_zero]
