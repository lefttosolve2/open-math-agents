import OMAStatements.S_mo_481667
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481667.main) := by
  intro h
  let Y (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1, 6 * t - 72 * t ^ 3; 6 * t, 1 + 36 * t ^ 2]
  let A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 + 432 * t ^ 4)⁻¹ •
      !![1296 * t ^ 3 - 36 * t, 6 - 216 * t ^ 2; 6 - 216 * t ^ 2, 432 * t ^ 3 + 36 * t]
  have key := h 2 A Y ?_ ?_ ?_ ?_ 1 ⟨zero_le_one, le_refl 1⟩ ![1, 1]
  · simp [Y, dotProduct, mulVec, Fin.sum_univ_two] at key
    linarith
  · intro t _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, transpose_apply]
  · refine ⟨2000, fun t ⟨ht0, ht1⟩ i j => ?_⟩
    have hd : (0 : ℝ) < 1 + 432 * t ^ 4 := by positivity
    have : 0 ≤ t ^ 2 := by positivity
    have : t ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ t ^ 3 := by positivity
    have : t ^ 3 ≤ 1 := by nlinarith
    have : 0 ≤ t ^ 4 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [A, abs_mul, abs_inv, abs_of_pos hd, inv_mul_le_iff₀ hd] <;>
      rw [abs_le] <;> constructor <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  · intro t _ i j
    have hd : (1 + 432 * t ^ 4 : ℝ) ≠ 0 := by positivity
    apply HasDerivAt.hasDerivWithinAt
    fin_cases i <;> fin_cases j <;>
      simp only [A, Y, mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one, cons_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
        Matrix.smul_apply, smul_eq_mul]
    · refine (hasDerivAt_const t 1).congr_deriv ?_; ring
    · refine (((hasDerivAt_id t).const_mul 6).sub
        ((hasDerivAt_pow 3 t).const_mul 72)).congr_deriv ?_
      simp; field_simp <;> ring
    · refine ((hasDerivAt_id t).const_mul 6).congr_deriv ?_; field_simp <;> ring
    · refine (((hasDerivAt_pow 2 t).const_mul 36).const_add 1).congr_deriv ?_
      simp; field_simp <;> ring
