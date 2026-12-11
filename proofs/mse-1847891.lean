import OMAStatements.S_mse_1847891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1847891.main := by
  intro x hx
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx
    (f := fun _ => Real.exp (-x ^ 2)) (g := fun t => Real.exp (-t ^ 2)) continuousOn_const
    (by fun_prop)
    (fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
    ⟨0, ⟨le_refl 0, hx.le⟩, Real.exp_lt_exp.mpr (by nlinarith)⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h
