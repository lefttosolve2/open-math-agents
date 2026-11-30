import OMAStatements.S_mo_487403
import Mathlib

-- With x = arctan (1/3) and y = arctan (1/7): arctan (1/2) = x + y and π/4 = 2x + y (arctan_add),
-- so arctan 1 = 2x + y, arctan 2 = 3x + y, arctan 3 = 3x + 2y, arctan 7 = 4x + y
-- (arctan t = π/2 - arctan (1/t)), and the quadratic form vanishes identically.

namespace OMA.Proof_mo_487403

open Real

theorem main_proof :
    15 * Real.arctan 1 ^ 2 - 10 * Real.arctan 2 ^ 2 - 2 * Real.arctan 3 ^ 2 +
      3 * Real.arctan 7 ^ 2 = 0 := by
  set x := arctan (1 / 3) with hx
  set y := arctan (1 / 7) with hy
  have h2 : arctan (1 / 2) = x + y := by
    rw [hx, hy, arctan_add (by norm_num)]
    norm_num
  have h1 : arctan 1 = 2 * x + y := by
    have : arctan (1 / 2) + arctan (1 / 3) = arctan 1 := by
      rw [arctan_add (by norm_num)]
      norm_num
    linarith
  have hpi : π / 4 = 2 * x + y := by rw [← arctan_one, h1]
  have i2 : arctan 2 = π / 2 - arctan (1 / 2) := by
    rw [← arctan_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have i3 : arctan 3 = π / 2 - x := by
    rw [hx, ← arctan_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num
  have i7 : arctan 7 = π / 2 - y := by
    rw [hy, ← arctan_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 7)]
    norm_num
  have hp : π = 8 * x + 4 * y := by linarith
  rw [h1, i2, i3, i7, h2, hp]
  ring

end OMA.Proof_mo_487403

open OMA.Proof_mo_487403 in
theorem OMA.solution : type_of% @OMA.S_mo_487403.main := main_proof
