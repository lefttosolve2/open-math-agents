import OMAStatements.S_mse_2422791
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2422791.main := by
  intro x y hx hy
  have e : |Real.sqrt x - Real.sqrt y| = Real.sqrt ((Real.sqrt x - Real.sqrt y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [e]
  apply Real.sqrt_le_sqrt
  have hx' := Real.sq_sqrt hx
  have hy' := Real.sq_sqrt hy
  have h0 := Real.sqrt_nonneg x
  have h0' := Real.sqrt_nonneg y
  rcases le_total x y with h | h
  · have hs : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · have hs : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt h
    rw [abs_of_nonneg (by linarith)]
    nlinarith
