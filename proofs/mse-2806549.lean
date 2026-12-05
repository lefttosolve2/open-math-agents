import OMAStatements.S_mse_2806549
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2806549.main := by
  intro n _
  have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  apply (Nat.modEq_iff_dvd' h1).1
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize n % 6 = r at *
  interval_cases r <;> first | decide | simp
