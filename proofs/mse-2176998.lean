import OMAStatements.S_mse_2176998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2176998.main := by
  intro m _
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have hx : (2 : ZMod (2 ^ 2 ^ m + 1)) ^ 2 ^ m = -1 := by
    have h0 : ((2 ^ 2 ^ m + 1 : ℕ) : ZMod (2 ^ 2 ^ m + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx2 : (2 : ZMod (2 ^ 2 ^ m + 1)) ^ 2 ^ (m + 1) = 1 := by
    rw [pow_succ, pow_mul, hx]
    norm_num
  have hle : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have e : (2 : ZMod (2 ^ 2 ^ m + 1)) ^ 2 ^ 2 ^ m = ((2 : ZMod (2 ^ 2 ^ m + 1)) ^ 2 ^ (m + 1)) ^ 2 ^ (2 ^ m - (m + 1)) := by
    rw [← pow_mul]
    congr 1
    rw [← pow_add]
    congr 1
    omega
  rw [e, hx2, one_pow]
