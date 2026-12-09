import OMAStatements.S_mo_151376

open OMA.S_mo_151376
open Matrix

namespace OMA.P_mo_151376

noncomputable def data : Mat := fun i j => if (i.val = 0 ∧ (j.val = 0 ∨ j.val = 1)) ∨ (i.val = 1 ∧ (j.val = 2 ∨ j.val = 3)) ∨
  (i.val = 2 ∧ (j.val = 0 ∨ j.val = 2)) ∨ (i.val = 3 ∧ (j.val = 1 ∨ j.val = 3)) then 2 else 0
noncomputable def A : Mat := fun i j => if i.val = j.val then 2 else 2/3
noncomputable def B : Mat := fun i j => if i.val = j.val then 2 else if i.val / 2 = j.val / 2 then -1/2 else 1/2
noncomputable def C : Mat := fun i j => if i.val = j.val then 2 else if i.val / 2 = j.val / 2 then 0 else 1
noncomputable def t : ℝ := Real.sqrt 2

lemma two_ne_zero : (2 : Fin 4) ≠ 0 := by decide
lemma three_ne_zero : (3 : Fin 4) ≠ 0 := by decide

lemma tsq : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma emp : empirical data = C := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.coe_ofNat_eq_mod, two_ne_zero, three_ne_zero, empirical, data, C, Matrix.mul_apply, Fin.sum_univ_four]

lemma ca : covariance 0 (fun _ => t) (1/3) 0 = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, -Fin.val_inj, Fin.coe_ofNat_eq_mod, covariance, A, Matrix.diagonal_apply, Matrix.vecMulVec_apply, tsq] <;>
    nlinarith only [tsq]

lemma cb : covariance 0 (fun i => if i.val < 2 then t else -t) (-1/4) 0 = B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, -Fin.val_inj, Fin.coe_ofNat_eq_mod, covariance, B, Matrix.diagonal_apply, Matrix.vecMulVec_apply, tsq] <;>
    nlinarith only [tsq]

lemma sqpos (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hx (funext hn)
  obtain ⟨i, hi⟩ := h
  fin_cases i <;> (first | change x 0 ≠ 0 at hi | change x 1 ≠ 0 at hi | change x 2 ≠ 0 at hi | change x 3 ≠ 0 at hi) <;>
    have hp := sq_pos_of_ne_zero hi <;>
    nlinarith only [hp, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

lemma pdA : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.coe_ofNat_eq_mod, A, Matrix.conjTranspose_apply]
  · intro x hx
    have hp := sqpos x hx
    norm_num [Fin.coe_ofNat_eq_mod, two_ne_zero, three_ne_zero, dotProduct, Matrix.mulVec, Fin.sum_univ_four, A]
    nlinarith only [hp, sq_nonneg (x 0 + x 1 + x 2 + x 3)]

lemma pdB : B.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.coe_ofNat_eq_mod, B, Matrix.conjTranspose_apply]
  · intro x hx
    have hp := sqpos x hx
    norm_num [Fin.coe_ofNat_eq_mod, two_ne_zero, three_ne_zero, dotProduct, Matrix.mulVec, Fin.sum_univ_four, B]
    nlinarith only [hp, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 2),
      sq_nonneg (x 0 + x 3), sq_nonneg (x 1 + x 2), sq_nonneg (x 1 + x 3),
      sq_nonneg (x 2 - x 3)]

lemma lower (a b c d e f : ℝ) (h1 : c*f = a*b) (h2 : d*e = a*b) :
    4/3 ≤ a^2+b^2+(1-c)^2+(1-d)^2+(1-e)^2+(1-f)^2 := by
  have h : 3*(c+d+e+f)^2 ≤ 8*(a^2+b^2+c^2+d^2+e^2+f^2) := by
    nlinarith only [h1, h2, sq_nonneg (c-f), sq_nonneg (d-e),
      sq_nonneg (c+f-d-e), sq_nonneg (a-b)]
  nlinarith only [h, sq_nonneg (c+d+e+f-8/3)]

lemma cov_apply (u : Fin 4 → ℝ) (r s : ℝ) (i j : Fin 4) :
    covariance 0 u r s i j = if i.val = j.val then u i^2 else r*u i*u j := by
  by_cases hij : i = j
  · subst j
    simp [covariance, Matrix.vecMulVec_apply, Matrix.diagonal_apply] <;> ring
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [covariance, Matrix.vecMulVec_apply, Matrix.diagonal_apply, hij, hv] <;> ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma optimal (u : Fin 4 → ℝ) (r s : ℝ) :
    loss data A ≤ loss data (covariance 0 u r s) := by
  have h := lower (r*u 0*u 1) (r*u 2*u 3) (r*u 0*u 2) (r*u 0*u 3)
    (r*u 1*u 2) (r*u 1*u 3) (by ring) (by ring)
  have hA : loss data A = 8/3 := by
    norm_num [Fin.coe_ofNat_eq_mod, two_ne_zero, three_ne_zero, loss, emp, A, C, Fin.sum_univ_four]
  have hC : loss data (covariance 0 u r s) =
      (2-u 0^2)^2+(2-u 1^2)^2+(2-u 2^2)^2+(2-u 3^2)^2 +
      2*((r*u 0*u 1)^2+(r*u 2*u 3)^2+(1-r*u 0*u 2)^2+(1-r*u 0*u 3)^2+
        (1-r*u 1*u 2)^2+(1-r*u 1*u 3)^2) := by
    norm_num [Fin.coe_ofNat_eq_mod, two_ne_zero, three_ne_zero, loss, emp, C, cov_apply, Fin.sum_univ_four]
    ring
  rw [hA,hC]
  linarith only [h, sq_nonneg (2-u 0^2), sq_nonneg (2-u 1^2),
    sq_nonneg (2-u 2^2), sq_nonneg (2-u 3^2)]

noncomputable def IA : Mat :=
  fun i j => if i.val = j.val then 5/8 else -1/8
noncomputable def IB : Mat :=
  fun i j => if i.val = j.val then 4/5 else if i.val / 2 = j.val / 2 then 2/5 else -2/5

lemma one_val (i j : Fin 4) : (1 : Mat) i j = if i.val = j.val then 1 else 0 := by
  rw [Matrix.one_apply]
  congr 1
  exact propext Fin.ext_iff

lemma invA : A⁻¹ = IA := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.coe_ofNat_eq_mod, A, IA, two_ne_zero, three_ne_zero, Matrix.mul_apply, one_val, Fin.sum_univ_four]

lemma invB : B⁻¹ = IB := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.coe_ofNat_eq_mod, B, IB, two_ne_zero, three_ne_zero, Matrix.mul_apply, one_val, Fin.sum_univ_four]

lemma detA : A.det = 256/27 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Fin.coe_ofNat_eq_mod, Matrix.det_fin_three, Matrix.submatrix_apply, A, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]

lemma detB : B.det = 125/16 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Fin.coe_ofNat_eq_mod, Matrix.det_fin_three, Matrix.submatrix_apply, B, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]

lemma trA : (data.transpose * IA * data).trace = 16 := by
  norm_num [Fin.coe_ofNat_eq_mod, Matrix.trace, Matrix.diag, Matrix.mul_apply, data, IA, two_ne_zero, three_ne_zero, Fin.sum_univ_four]

lemma trB : (data.transpose * IB * data).trace = 64/5 := by
  norm_num [Fin.coe_ofNat_eq_mod, Matrix.trace, Matrix.diag, Matrix.mul_apply, data, IB, two_ne_zero, three_ne_zero, Fin.sum_univ_four]

end OMA.P_mo_151376

open OMA.P_mo_151376

theorem OMA.solution : type_of% @OMA.S_mo_151376.main := by
  refine ⟨0, data, (fun _ => t), (fun i => if i.val < 2 then t else -t), 1/3, 0, -1/4, 0, ?_⟩
  rw [ca, cb]
  refine ⟨pdA, pdB, fun u r s _ => optimal u r s, ?_⟩
  rw [logLikelihood, logLikelihood, detA, detB, invA, invB, trA, trB]
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 125/16) (by norm_num : (125/16:ℝ) < 256/27)
  linarith
