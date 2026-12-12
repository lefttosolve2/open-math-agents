import OMAStatements.S_mse_1801797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1801797.main := by
  intro x h0 hr n
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    have h := hr (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    rw [ih] at h
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    apply mul_left_cancel₀ hn.ne'
    linear_combination h
