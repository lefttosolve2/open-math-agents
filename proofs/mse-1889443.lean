import OMAStatements.S_mse_1889443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1889443.main := by
  intro f a b hab hf hint x hx
  by_contra hne
  have hpos : (0 : ℝ) < f x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have hlt : (∫ y in a..b, (0 : ℝ)) < ∫ y in a..b, f y ^ 2 :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0 : ℝ)) (g := fun y => f y ^ 2) hab continuousOn_const (hf.pow 2)
      (fun y _ => sq_nonneg (f y)) ⟨x, hx, hpos⟩
  rw [intervalIntegral.integral_zero, hint] at hlt
  exact lt_irrefl _ hlt
