import OMAStatements.S_mo_402933
import Mathlib

/-!
The constraints make the first two coordinates have equal squares and zero product.
The dual bound follows by adding its first two diagonal inequalities.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_402933.main := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0,0,0; 0,0,0; 0,0,1]
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; 0,-1,0; 0,0,0]
  let C : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0; 1,0,0; 0,0,0]
  refine ⟨A, B, C, ?_, ?_, ?_, 1, 0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, zero_lt_one⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · refine ⟨![0,0,1], ?_⟩
    norm_num [A, B, C, dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · rintro c ⟨u, hu, hb, hc, rfl⟩
    simp [A, B, C, dotProduct, mulVec, Fin.sum_univ_three] at *
    have hz : u 0 * u 1 = 0 := by linarith [mul_comm (u 0) (u 1)]
    rcases mul_eq_zero.mp hz with h | h <;> rw [h] at hb hu <;> nlinarith
  · refine ⟨0, 0, ?_⟩
    have ha : A = diagonal (![0,0,1] : Fin 3 → ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [zero_smul, add_zero, sub_zero, ha, posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact zero_le_one
  · rintro l ⟨t, v, h⟩
    have h₀ := h.diag_nonneg (i := 0)
    have h₁ := h.diag_nonneg (i := 1)
    norm_num [A, B, C, Matrix.one_apply] at h₀ h₁
    linarith
