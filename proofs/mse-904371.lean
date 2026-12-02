import OMAStatements.S_mse_904371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_904371.main := by
  intro a b c ha hb hc h1 h2
  rw [eq_div_iff (by positivity)]
  have h3 : 2 * a = b + c := by linarith
  nlinarith [h3, h2]
