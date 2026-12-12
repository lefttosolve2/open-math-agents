import OMAReductions.R_mo_275818_R1
import Mathlib

open OMA.S_mo_275818 Matrix Finset

theorem OMA.orthU (c : ℝ) (hc : c * c = 1 / 2) (e : ℝ) (he : e * e = 1) :
    orth !![7 * c / 5, e * c / 5; -c / 5, e * (7 * c / 5)] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    nlinarith [hc, he, mul_self_nonneg (c * e), congrArg (fun t => t * (c * c)) he]

theorem OMA.orthV (c : ℝ) (hc : c * c = 1 / 2) : orth !![c, c; -c, c] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> linarith

theorem OMA.fact (c : ℝ) (hc : c * c = 1 / 2) (e : ℝ) :
    witness = !![7 * c / 5, e * c / 5; -c / 5, e * (7 * c / 5)] * diagonal ![10, 0] * !![c, c; -c, c]ᵀ := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [witness, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.vecMul, dotProduct] <;> linarith

theorem OMA.adm : admissible witness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [witness, Matrix.transpose_apply] at this
  · intro i; fin_cases i <;> simp [witness]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [witness] at hij ⊢
  · intro i; fin_cases i <;> simp [witness, Finset.sum_erase] <;> norm_num

theorem OMA.rk : witness.rank = 1 := by
  apply le_antisymm
  · have : witness = vecMulVec ![7, -1] ![1, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witness, vecMulVec_apply]
    rw [this]; exact Matrix.rank_vecMulVec_le _ _
  · by_contra h
    have h0 : witness.rank = 0 := by omega
    unfold Matrix.rank at h0
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    have := congrFun (congrArg (fun f => f ![1, 0]) h0) 0
    simp [witness, Matrix.mulVec, dotProduct] at this

theorem OMA.solution : OMA.R_mo_275818_R1.H1 := by
  have hc : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  refine ⟨OMA.adm, OMA.rk, _, _, _, ![10, 0],
    ⟨OMA.orthU _ hc (-1) (by norm_num), OMA.orthV _ hc, by simp, by simp, OMA.fact _ hc (-1)⟩,
    ⟨OMA.orthU _ hc 1 (by norm_num), OMA.orthV _ hc, by simp, by simp, OMA.fact _ hc 1⟩, ?_, ?_⟩ <;>
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> linarith
