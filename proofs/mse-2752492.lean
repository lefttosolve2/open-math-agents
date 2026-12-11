import OMAStatements.S_mse_2752492
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2752492.main := by
  intro r s d hirr h
  have hd : (0 : ℝ) ≤ d := by
    by_contra hneg
    push_neg at hneg
    apply hirr
    refine ⟨0, ?_⟩
    rw [Real.sqrt_eq_zero'.mpr hneg.le]
    simp
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
  have hAB : ((r : ℝ) ^ 3 + 3 * r * s ^ 2 * d - 3 * r - 1) + (3 * (r : ℝ) ^ 2 * s + s ^ 3 * d - 3 * s) * Real.sqrt d = 0 := by
    linear_combination h - (3 * (r : ℝ) * s ^ 2 + (s : ℝ) ^ 3 * Real.sqrt d) * hsq
  have hBr : 3 * (r : ℝ) ^ 2 * s + s ^ 3 * d - 3 * s = 0 := by
    by_contra hB
    apply hirr
    refine ⟨-(r ^ 3 + 3 * r * s ^ 2 * d - 3 * r - 1) / (3 * r ^ 2 * s + s ^ 3 * d - 3 * s), ?_⟩
    push_cast
    rw [div_eq_iff hB]
    linear_combination -hAB
  have hBq : 3 * r ^ 2 * s + s ^ 3 * d - 3 * s = 0 := by exact_mod_cast hBr
  refine ⟨hBq, ?_⟩
  have hA : (r : ℝ) ^ 3 + 3 * r * s ^ 2 * d - 3 * r - 1 = 0 := by
    linear_combination hAB - Real.sqrt d * hBr
  linear_combination hA - Real.sqrt d * hBr + (3 * (r : ℝ) * s ^ 2 - (s : ℝ) ^ 3 * Real.sqrt d) * hsq
