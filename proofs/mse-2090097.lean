import OMAStatements.S_mse_2090097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2090097.main := by
  intro n hn ⟨q, hq⟩
  have hirr := irrational_sqrt_natCast_iff.mpr hn
  apply hirr
  refine ⟨|q|, ?_⟩
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hq
