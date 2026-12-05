import OMAStatements.S_mse_2430658
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2430658.main := by
  intro x y
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  constructor
  · rintro ⟨hy, hd⟩
    rw [Real.sqrt_inj (by positivity) (by norm_num)] at hd
    subst hy
    have hq : ((x + 1) ^ 2 - 5) * ((x + 1) ^ 2 + 2) = 0 := by nlinarith
    have hx : (x + 1) ^ 2 = 5 := by
      rcases mul_eq_zero.1 hq with h | h
      · linarith
      · nlinarith [sq_nonneg (x + 1)]
    refine ⟨?_, by linarith⟩
    have hf : (x + 1 - Real.sqrt 5) * (x + 1 + Real.sqrt 5) = 0 := by nlinarith
    rcases mul_eq_zero.1 hf with h | h
    · left; linarith
    · right; linarith
  · rintro ⟨hx, rfl⟩
    have hx2 : (x + 1) ^ 2 = 5 := by rcases hx with hx | hx <;> rw [hx] <;> nlinarith
    refine ⟨by linarith, ?_⟩
    congr 1
    nlinarith
