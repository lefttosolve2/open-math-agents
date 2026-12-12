import OMAStatements.S_mse_283440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_283440.main := by
  intro h hh
  have hp : 0 < 1 + h := by linarith
  have hp' : 1 + h ≠ 0 := hp.ne'
  have h1 := Real.add_one_le_exp (-(h / (1 + h)))
  have e : -(h / (1 + h)) + 1 = 1 / (1 + h) := by field_simp <;> ring
  rw [e, Real.exp_neg, one_div, inv_le_inv₀ hp (Real.exp_pos _)] at h1
  exact h1
