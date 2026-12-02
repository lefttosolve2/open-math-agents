import OMAReductions.R_arxiv_2509_07792_R1_H1_R1

namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H3

open Complex Filter Topology

theorem hasSum_inv_sq_shift_two :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have e1 : (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
    funext n
    push_cast
    ring
  have e2 : (∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) = 1 := by norm_num [Finset.sum_range_succ]
  rw [e2, e1] at h
  exact h

theorem norm_zeta_sub_one_lt (t : ℝ) : ‖riemannZeta (2 + t * I) - 1‖ < 1 := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + t * I)) := by
    have := (Complex.summable_one_div_nat_cpow (p := 2 + t * I)).mpr hs
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hb : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ (2 + t * I)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : (((n + 1 : ℕ) : ℂ)) + 1 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  calc _ ≤ Real.pi ^ 2 / 6 - 1 := tsum_of_norm_bounded hasSum_inv_sq_shift_two hb
    _ < 1 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem zeta_re_pos (t : ℝ) : 0 < (riemannZeta (2 + t * I)).re := by
  have h := norm_zeta_sub_one_lt t
  have h2 := abs_re_le_norm (riemannZeta (2 + t * I) - 1)
  rw [sub_re, one_re] at h2
  have := neg_abs_le ((riemannZeta (2 + t * I)).re - 1)
  linarith

theorem line_ne_one (t : ℝ) : (2 + t * I : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem continuous_line : Continuous fun t : ℝ => (2 + t * I : ℂ) := by fun_prop

theorem continuous_zeta_line : Continuous fun t : ℝ => riemannZeta (2 + t * I) :=
  differentiableOn_riemannZeta.continuousOn.comp_continuous continuous_line
    fun t => line_ne_one t

theorem continuous_deriv_zeta_line : Continuous fun t : ℝ => deriv riemannZeta (2 + t * I) :=
  (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn.comp_continuous
    continuous_line fun t => line_ne_one t

theorem continuous_logDeriv_line :
    Continuous fun t : ℝ => logDeriv riemannZeta (2 + t * I) := by
  simp only [logDeriv_apply]
  exact continuous_deriv_zeta_line.div continuous_zeta_line fun t h => by
    have := zeta_re_pos t
    rw [h, zero_re] at this
    exact lt_irrefl _ this

theorem hasDerivAt_log_zeta_line (t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.log (riemannZeta (2 + x * I)))
      (I * logDeriv riemannZeta (2 + t * I)) t := by
  have hζ : HasDerivAt riemannZeta (deriv riemannZeta (2 + t * I)) (2 + t * I) :=
    (differentiableAt_riemannZeta (line_ne_one t)).hasDerivAt
  have hlin : HasDerivAt (fun x : ℝ => (2 + x * I : ℂ)) I t := by
    have := (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add 2
    simpa using this
  have hcomp := hζ.comp t hlin
  have hslit : riemannZeta (2 + t * I) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (zeta_re_pos t))
  have := hcomp.clog_real hslit
  simp only [Function.comp_apply] at this
  convert this using 1
  rw [logDeriv_apply]
  ring

theorem solution_core (T : ℝ) :
    |∫ t in (0 : ℝ)..T, (logDeriv riemannZeta (2 + t * I)).re| ≤ Real.pi / 2 := by
  have hint : IntervalIntegrable (fun t : ℝ => I * logDeriv riemannZeta (2 + t * I))
      MeasureTheory.volume 0 T :=
    (continuous_const.mul continuous_logDeriv_line).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_log_zeta_line x) hint
  have hre : (fun t : ℝ => (logDeriv riemannZeta (2 + t * I)).re) =
      fun t : ℝ => imCLM (I * logDeriv riemannZeta (2 + t * I)) := by
    funext t
    rw [imCLM_apply, I_mul_im]
  rw [hre, ContinuousLinearMap.intervalIntegral_comp_comm imCLM hint, hftc, imCLM_apply,
    sub_im, log_im, log_im]
  have h2 : (2 + ((0 : ℝ) : ℂ) * I : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; ring
  have harg0 : (riemannZeta (2 + ((0 : ℝ) : ℂ) * I)).arg = 0 := by
    rw [h2]
    have : riemannZeta ((2 : ℝ) : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
      push_cast
      exact riemannZeta_two
    rw [this, arg_ofReal_of_nonneg (by positivity)]
  rw [harg0, sub_zero]
  exact abs_arg_le_pi_div_two_iff.mpr (zeta_re_pos T).le

end OMA.P_arxiv_2509_07792_R1_H1_R1_H3

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H3 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H3.solution_core
