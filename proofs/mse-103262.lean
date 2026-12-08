import OMAStatements.S_mse_103262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_103262.main := by
  intro H hH
  rw [eq_top_iff]
  intro y _
  have hn : (H.index : ℝ) ≠ 0 := by exact_mod_cast hH.index_ne_zero
  have hmem := H.nsmul_index_mem (y / H.index)
  rw [nsmul_eq_mul, mul_div_cancel₀ y hn] at hmem
  exact hmem
