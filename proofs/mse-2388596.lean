import OMAStatements.S_mse_2388596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2388596.main := by
  intro n _
  constructor
  · refine ⟨(n.factorial : ℝ), fun x hx => ?_⟩
    have h := Real.pow_div_factorial_le_exp _ hx n
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hf] at h
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos x)]
    linarith
  · have h := Real.GammaIntegral_convergent (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, Real.rpow_natCast]
