import OMAStatements.S_mo_435891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  open PowerSeries in
  constructor
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul]
      simp [Nat.factorial_succ,mul_comm]
  · have hC : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat (C (R := ℚ)) 2).symm
    rw [hC,mul_assoc]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_C_mul,coeff_succ_X_mul,coeff_rescale]
      simp
      rw [show (4 : ℚ) = 2^2 by norm_num, ← pow_mul]
      rw [← mul_assoc, ← pow_succ', ← pow_add]
      congr 1
      ring
