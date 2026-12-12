import OMAStatements.S_mse_4863654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4863654.main := by
  intro h
  have key : ∀ n : ℕ, ‖Complex.exp (Complex.I * n)‖ = 1 := by
    intro n
    rw [mul_comm, ← Complex.ofReal_natCast]
    exact Complex.norm_exp_ofReal_mul_I n
  have h1 := h.tendsto_atTop_zero.norm
  simp only [key, norm_zero] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
