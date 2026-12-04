import OMAStatements.S_mo_370883
import Mathlib

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  let M (v : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, v.1, v.2; v.1, 0, 0; v.2, 0, 0]
  let f : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := M
      map_add' := by
        intro a b
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, Matrix.add_apply]
      map_smul' := by
        intro c a
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, Matrix.smul_apply] }
  have hi : Function.Injective f := by
    intro a b h
    exact Prod.ext
      (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 1) h)
      (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 2) h)
  refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
  · simp [LinearMap.finrank_range_of_inj hi, Module.finrank_prod]
  · rintro A ⟨v,rfl⟩
    change (M v).IsSymm ∧ (M v).trace = 0
    constructor
    · change (M v)ᵀ = M v
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · simp [Matrix.trace, Fin.sum_univ_three, M]
  · rintro A ⟨v,rfl⟩ hA
    have hv : v ≠ 0 := fun e => hA (by rw [e, map_zero])
    have hpos : 0 < v.1^2 + v.2^2 := by
      by_contra! h
      have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      exact hv (Prod.ext h₁ h₂)
    let t := Real.sqrt (v.1^2 + v.2^2)
    have ht : 0 < t := Real.sqrt_pos.mpr hpos
    have hs : t^2 = v.1^2 + v.2^2 := Real.sq_sqrt hpos.le
    refine ⟨-t, 0, t, neg_lt_zero.mpr ht, ht, ?_⟩
    have hc : (C t : ℝ[X])^2 = (C v.1)^2 + (C v.2)^2 := by
      simpa only [map_pow, map_add] using congrArg (C : ℝ →+* ℝ[X]) hs
    change (M v).charmatrix.det = _
    rw [Matrix.det_fin_three]
    have diag (i : Fin 3) : (M v).charmatrix i i = (X : ℝ[X]) := by
      rw [Matrix.charmatrix_apply_eq, show M v i i = 0 by fin_cases i <;> rfl, map_zero, sub_zero]
    have off (i j : Fin 3) (h : i ≠ j) (r : ℝ) (e : M v i j = r) :
        (M v).charmatrix i j = -C r := by
      rw [Matrix.charmatrix_apply_ne _ _ _ h, e]
    rw [diag 0, diag 1, diag 2, off 0 1 (by decide) v.1 rfl,
      off 1 0 (by decide) v.1 rfl, off 0 2 (by decide) v.2 rfl,
      off 2 0 (by decide) v.2 rfl, off 1 2 (by decide) 0 rfl,
      off 2 1 (by decide) 0 rfl]
    simp only [map_zero, neg_zero, map_neg, sub_zero]
    linear_combination (X : ℝ[X])*hc
