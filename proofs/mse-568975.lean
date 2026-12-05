import OMAStatements.S_mse_568975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_568975.main := by
  intro φ
  have h := map_mul φ Complex.I Complex.I
  rw [Complex.I_mul_I, map_neg, map_one] at h
  have h1 := congrArg Prod.fst h
  simp only [Prod.fst_neg, Prod.fst_one, Prod.fst_mul] at h1
  nlinarith [sq_nonneg (φ Complex.I).1]
