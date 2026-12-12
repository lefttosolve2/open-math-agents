import OMAStatements.S_mse_2084671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2084671.main := by
  intro q hq
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ q = s ^ 2 :=
    ⟨Real.sqrt q, Real.sqrt_nonneg q, (Real.sq_sqrt hq).symm⟩
  have e1 : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs
  have e2 : Real.sqrt (2 * s ^ 2) = Real.sqrt 2 * s := by
    rw [Real.sqrt_mul (by norm_num), e1]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [e1, e2]
  linear_combination s ^ 4 * (Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 2) * h2
