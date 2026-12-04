import OMAStatements.S_mo_275306
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro α N ha0 ha1 hN
  rw [integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  have e : N * N ^ (-α + 1) = N ^ (2 - α) := by
    rw [← Real.rpow_one_add' hN.le (by linarith)]; congr 1; ring
  have e2 : (1 - α + 1) = 2 - α := by ring
  have h1 : -α + 1 ≠ 0 := by linarith
  have h2 : 2 - α ≠ 0 := by linarith
  have h3 : 1 - α ≠ 0 := by linarith
  rw [e2, mul_div_assoc', sub_zero, sub_zero, e]
  field_simp
  ring
