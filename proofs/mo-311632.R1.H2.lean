import OMAReductions.R_mo_311632_R1

/-!
A derivative estimate at the roots of a complex polynomial. The factors
max(1, ‖x‖) from evaluation combine into the root product for Mahler measure.
-/

open Polynomial Finset

private theorem deriv_le (P : ℂ[X]) (x : ℂ) :
    ‖eval x P.derivative‖ ≤ (P.natDegree:ℝ) * (∑ i ∈ P.support, ‖P.coeff i‖) * (max 1 ‖x‖)^(P.natDegree-1) := by
  rw [derivative_apply, sum_def, eval_finsetSum, mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      mul_comm ‖P.coeff i‖]
  have h : i ≤ P.natDegree := le_natDegree_of_mem_supp _ hi
  have h' : 0 ≤ max 1 ‖x‖ := le_trans zero_le_one (le_max_left _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _))
    ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le_sub_right h 1)))
    (by positivity) (by positivity)

theorem OMA.solution : OMA.R_mo_311632_R1.H2 := by
  intro p hd
  have hm := p.mahlerMeasure_eq_leadingCoeff_mul_prod_roots
  rw [show (p.roots.map (fun a => max 1 ‖a‖)).prod =
      ∏ x ∈ p.roots.toFinset, max 1 ‖x‖ by
    rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hd]] at hm
  refine (mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun x _ => deriv_le p x)) (by positivity)).trans ?_
  rw [prod_mul_distrib, prod_const, Multiset.toFinset_card_of_nodup hd,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, prod_pow, mul_left_comm, ← mul_pow, ← hm]
