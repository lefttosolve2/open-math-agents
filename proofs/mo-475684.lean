import OMAStatements.S_mo_475684
import Mathlib

open Complex (I im mul_im mul_re re)
open Matrix

private def mat (c : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(c 0 : ℂ), 0, c 1 + c 2 * I;
    0, c 0, c 3 + c 4 * I;
    c 1 - c 2 * I, c 3 - c 4 * I, c 0]

private def lmap : (Fin 5 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun := mat
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [mat, add_mul] <;> ring
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Complex.real_smul, mul_sub, mul_assoc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475684.main) := by
  intro h
  have hinj : Function.Injective lmap := fun c d he => by
    have g (i j) := congrFun (congrFun he i) j
    funext i; fin_cases i
    · simpa [lmap, mat] using congrArg re (g 0 0)
    · simpa [lmap, mat] using congrArg re (g 0 2)
    · simpa [lmap, mat] using congrArg im (g 0 2)
    · simpa [lmap, mat] using congrArg re (g 1 2)
    · simpa [lmap, mat] using congrArg im (g 1 2)
  obtain ⟨_, ⟨c, rfl⟩, hr⟩ := h 3 (by decide) (LinearMap.range lmap)
    (by rw [LinearMap.finrank_range_of_inj hinj]; simp)
    ⟨![1, 0, 0, 0, 0], by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [lmap, mat, one_apply, cons_val_two, cons_val_three, cons_val_four]⟩
    (by
      rintro _ ⟨c, rfl⟩
      refine IsHermitian.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [lmap, mat, star_add, star_sub, star_mul] <;> ring)
  change (mat c).rank = 1 at hr
  have hm (f : Fin 2 → Fin 3) : re ((mat c).submatrix f f).det = 0 := by
    suffices ((mat c).submatrix f f).det = 0 by simp [this]
    by_contra hd
    have h2 : ((mat c).submatrix f f).rank = 2 := by simpa using rank_of_det_ne_zero hd
    have hle := (mat c).rank_submatrix_le f f
    omega
  have h01 := hm ![0, 1]; have h02 := hm ![0, 2]; have h12 := hm ![1, 2]
  simp only [det_fin_two, submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat, of_apply, cons_val_two, vecHead, vecTail] at h01 h02 h12
  norm_num [mul_re, mul_im] at h01 h02 h12
  have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0)]
  have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
  have hc2 : c 2 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
  have hc3 : c 3 = 0 := by nlinarith [sq_nonneg (c 3), sq_nonneg (c 4)]
  have hc4 : c 4 = 0 := by nlinarith [sq_nonneg (c 3), sq_nonneg (c 4)]
  have hz : mat c = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [mat, hc0, hc1, hc2, hc3, hc4]
  simp [hz] at hr
