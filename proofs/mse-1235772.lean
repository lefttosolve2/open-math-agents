import OMAStatements.S_mse_1235772
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1235772.main := by
  intro n
  calc n.choose (n / 2) ≤ (2 * n).choose (n / 2) := Nat.choose_le_choose _ (by omega)
    _ ≤ (2 * n).choose (2 * n / 2) := Nat.choose_le_middle _ _
    _ = (2 * n).choose n := by rw [Nat.mul_div_cancel_left n (by norm_num)]
