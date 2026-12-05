import OMAStatements.S_mse_108470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_108470.main := by
  intro T h2 hr k hk
  induction k, hk using Nat.le_induction with
  | base => simpa using h2
  | succ k hk ih =>
    rw [hr (k + 1) (by omega), Nat.add_sub_cancel, ih, pow_succ]
    ring
