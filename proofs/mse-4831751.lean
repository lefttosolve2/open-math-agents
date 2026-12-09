import OMAStatements.S_mse_4831751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4831751.main := by
  intro n A hA x
  have L : ∀ y : Fin n → ℝ, A.mulVec (A.mulVec y) = 0 → A.mulVec y = 0 := by
    intro y hy
    have h1 : dotProduct (A.mulVec y) (A.mulVec y) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, hy]
      simp
    exact dotProduct_self_eq_zero.mp h1
  have e5 : A ^ 5 = A * (A * (A * (A * A))) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [e5]
  simp only [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    exact L _ (L _ (L _ (L _ h)))
