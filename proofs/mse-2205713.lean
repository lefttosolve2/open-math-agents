import OMAStatements.S_mse_2205713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2205713.main := by
  intro A c h
  have h1 := Matrix.aeval_self_charpoly A
  rw [h, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at h1
  exact h1
