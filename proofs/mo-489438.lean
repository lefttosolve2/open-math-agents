import OMAStatements.S_mo_489438
import Mathlib

open OMA.S_mo_489438
open scoped Matrix

private lemma column_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ (∑ j, ‖WithLp.toLp 2 (fun i => A i j)‖) * ‖x‖ := by
  have hv : WithLp.toLp 2 (A *ᵥ x.ofLp) =
      ∑ j, x.ofLp j • WithLp.toLp 2 (fun i => A i j) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_489438.main := by
  intro n T hT x
  let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (T *ᵥ x.ofLp)
  have hvec : WithLp.toLp 2 (T.adjugate *ᵥ y.ofLp) = T.det • x := by
    change WithLp.toLp 2 (T.adjugate *ᵥ (T *ᵥ x.ofLp)) = _
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have h := column_bound T.adjugate y
  rw [hvec, norm_smul] at h
  change ‖T.det‖ * ‖x‖ ≤ cofactorColumnSum T * ‖y‖ at h
  have hdet : T.det = ∏ i, T i i := Matrix.det_of_isUpperTriangular hT
  rw [hdet, norm_prod] at h
  have hnonneg : 0 ≤ cofactorColumnSum T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp : 0 < 1 + cofactorColumnSum T := by linarith
  change ((∏ i, ‖T i i‖) / (1 + cofactorColumnSum T)) * ‖x‖ ≤ ‖y‖
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith [norm_nonneg y]
