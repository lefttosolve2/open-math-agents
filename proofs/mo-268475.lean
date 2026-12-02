import OMAStatements.S_mo_268475
import Mathlib

open Matrix OMA.S_mo_268475

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  let φ : (Fin 3 → k) →ₗ[k] k := LinearMap.proj 1
  refine ⟨φ, ?_, ?_⟩
  · intro he
    have h := DFunLike.congr_fun he (![0,1,0] : Fin 3 → k)
    exact one_ne_zero h
  · intro g f f' h
    let M : Matrix (Fin 2) (Fin 2) k := g
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.det_coe
    have h2 : (2:k) = 0 := by exact_mod_cast (CharP.cast_eq_zero k 2)
    have hneg (x:k) : -x = x := by linear_combination -x*h2
    have hdet' : M 0 0 * M 1 1 + M 0 1 * M 1 0 = 1 := by
      simpa only [sub_eq_add_neg, hneg] using hdet
    have hx := h ![1,0]
    have hy := h ![0,1]
    have hxy := h ![1,1]
    change f' 1 = f 1
    simp only [quad, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, zero_add, add_zero,
      one_pow, zero_pow (by decide : (2:ℕ) ≠ 0)] at hx hy hxy
    change f' 0 = f 0 * M 0 0 ^ 2 + f 1 * M 0 0 * M 0 1 + f 2 * M 0 1 ^ 2 at hx
    change f' 2 = f 0 * M 1 0 ^ 2 + f 1 * M 1 0 * M 1 1 + f 2 * M 1 1 ^ 2 at hy
    change f' 0 + f' 1 + f' 2 = f 0 * (M 0 0 + M 1 0)^2 +
      f 1 * (M 0 0 + M 1 0) * (M 0 1 + M 1 1) + f 2 * (M 0 1 + M 1 1)^2 at hxy
    linear_combination hxy - hx - hy + f 1 * hdet' +
      (f 0 * M 0 0 * M 1 0 + f 2 * M 0 1 * M 1 1) * h2
