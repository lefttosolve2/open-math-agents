import OMAStatements.S_mo_510446
import Mathlib

-- Problem: Statistics of truncated unitary symmetric matrices
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Write T for the upper left 2 x 2 block of the unitary U and b for the first two entries of its
-- last column. Unitarity gives T T* = 1 - b b*. Any v with b* v = 0 is fixed by T T*; such a v is
-- (conj b1, -conj b0), or (1, 0) when b = 0.

open OMA.S_mo_510446 in
theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have e00 := congrFun (congrFun hUU 0) 0
  have e01 := congrFun (congrFun hUU 0) 1
  have e10 := congrFun (congrFun hUU 1) 0
  have e11 := congrFun (congrFun hUU 1) 1
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three] at e00 e01 e10 e11
  rw [Matrix.one_apply_eq] at e00 e11
  rw [Matrix.one_apply_ne (by decide)] at e01 e10
  have key : ∀ v : Fin 2 → ℂ, star (U 0 2) * v 0 + star (U 1 2) * v 1 = 0 →
      (trunc U * (trunc U).conjTranspose).mulVec v = v := by
    intro v hv
    funext i
    fin_cases i
    · show (trunc U * (trunc U).conjTranspose).mulVec v 0 = v 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.conjTranspose_apply, trunc, Fin.castSucc_zero, Fin.castSucc_one]
      linear_combination (v 0) * e00 + (v 1) * e01 - (U 0 2) * hv
    · show (trunc U * (trunc U).conjTranspose).mulVec v 1 = v 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.conjTranspose_apply, trunc, Fin.castSucc_zero, Fin.castSucc_one]
      linear_combination (v 0) * e10 + (v 1) * e11 - (U 1 2) * hv
  by_cases hb : U 0 2 = 0 ∧ U 1 2 = 0
  · refine ⟨![1, 0], ?_, key _ ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · simp [hb.1, hb.2]
  · refine ⟨![star (U 1 2), -star (U 0 2)], ?_, key _ ?_⟩
    · intro h
      apply hb
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h1, h0⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
