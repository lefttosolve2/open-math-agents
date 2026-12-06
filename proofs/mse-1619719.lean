import OMAStatements.S_mse_1619719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1619719.main := by
  intro x h0 h1
  have hs1 : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
  have hs : Real.sin (Real.arcsin (Real.sqrt x)) = Real.sqrt x :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) hs1
  have hθ0 : 0 ≤ Real.arcsin (Real.sqrt x) := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg x)
  have hθ1 : Real.arcsin (Real.sqrt x) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt h0
  have key : Real.sin (2 * Real.arcsin (Real.sqrt x) - Real.pi / 2) = 2 * x - 1 := by
    rw [Real.sin_sub_pi_div_two, Real.cos_two_mul, Real.cos_sq', hs, hsx]
    ring
  have h2 : Real.arcsin (2 * x - 1) = 2 * Real.arcsin (Real.sqrt x) - Real.pi / 2 := by
    rw [← key]
    exact Real.arcsin_sin (by linarith) (by linarith)
  rw [h2]
  ring
