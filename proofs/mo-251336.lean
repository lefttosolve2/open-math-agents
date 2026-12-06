import OMAStatements.S_mo_251336
import Mathlib
open OMA.S_mo_251336

theorem OMA.solution : type_of% @OMA.S_mo_251336.main := by
  intro I E _ _ _ _ v f G b
  have h c (hc : G.mulVec c = b) a : ‖f - fit v c‖ ^ 2 ≤ ‖f - fit v a‖ ^ 2 := by
    have o : inner ℝ (f - fit v c) (fit v c - fit v a) = 0 := by
      simp only [fit, ← Finset.sum_sub_distrib, ← sub_smul, inner_sum, real_inner_smul_right, inner_sub_left, sum_inner, real_inner_smul_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, G, b] at this
      simp only [real_inner_comm _ (v i)] at this
      rw [← this, ← Finset.mul_sum, ← mul_sub]
      simp [mul_comm]
    have := norm_add_sq_real (f - fit v c) (fit v c - fit v a)
    rw [o, sub_add_sub_cancel] at this
    nlinarith [sq_nonneg ‖fit v c - fit v a‖]
  refine ⟨h, fun hu => h _ (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]), fun d hd hg => h _ (funext fun i => ?_)⟩
  simp [Matrix.mulVec, dotProduct, hg, ite_mul, hd, ← mul_assoc]
