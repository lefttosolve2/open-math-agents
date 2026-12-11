import OMAStatements.S_mse_4848055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4848055.main := by
  intro a h0 hr n
  induction n with
  | zero => norm_num [h0]
  | succ k ih =>
    rw [hr (k + 1) (by omega), show k + 1 - 1 = k by omega, ih]
    ring
