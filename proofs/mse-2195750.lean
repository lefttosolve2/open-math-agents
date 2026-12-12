import OMAStatements.S_mse_2195750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2195750.main := by
  have h1 : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
    rw [summable_const_iff]
    norm_num
  have h2 : ¬ Summable (fun _ : ℕ => (-1 : ℝ)) := by
    rw [summable_const_iff]
    norm_num
  constructor
  · intro h
    apply h (fun _ => 1) (fun _ => -1) h1 h2
    exact summable_zero.congr (fun n => by norm_num)
  · intro h
    apply h (fun _ => 1) (fun _ => 1) h1 h1
    exact summable_zero.congr (fun n => by norm_num)
