import OMAStatements.S_mse_620230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_620230.main := by
  intro N hperm ⟨r, hr⟩
  have h9 := Nat.modEq_nine_digits_sum N
  rw [hperm.sum_eq] at h9
  unfold Nat.ModEq at h9
  norm_num at h9
  subst hr
  have hm : r * r % 9 = (r % 9) * (r % 9) % 9 := Nat.mul_mod r r 9
  have hlt : r % 9 < 9 := Nat.mod_lt r (by norm_num)
  generalize r % 9 = s at hm hlt
  interval_cases s <;> omega
