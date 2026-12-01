import OMAReductions.R_arxiv_2509_07792_R1_H1_R1

-- Step arxiv-2509.07792.R1.H1.R1.H3: hypothesis H3 of reduction arxiv-2509.07792.R1.H1.R1
-- Credit: @DataCraftsmanAU
-- On the line re s = 2, re ζ(s) ≥ 2 - π²/6 > 0, so log ζ(2 + it) is differentiable with derivative
-- i ζ'/ζ(2 + it). Hence the integral of re ζ'/ζ is arg ζ(2 + iT) - arg ζ(2) = arg ζ(2 + iT),
-- which lies in [-π/2, π/2] because ζ(2 + iT) is in the right half plane.

open Complex

namespace OMA.Arxiv250907792H3

theorem re_zeta_pos (t : ℝ) : 0 < (riemannZeta (2 + t * I)).re := by
  set s : ℂ := 2 + t * I with hs
  have hsre : s.re = 2 := by simp [hs]
  have h1 : 1 < s.re := by rw [hsre]; norm_num
  have hnorm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hc : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hc, norm_div, norm_one, norm_natCast_cpow_of_pos (Nat.succ_pos n), hsre, Real.rpow_two]
    push_cast
    ring
  have h2 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using this
  have hsumC : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm (by simpa only [hnorm] using h2.summable)
  have hζ : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
    exact hsumC.hasSum
  have hre := Complex.hasSum_re hζ
  have hb : HasSum (fun n : ℕ => (if n = 0 then (2 : ℝ) else 0) - 1 / ((n : ℝ) + 1) ^ 2)
      (2 - Real.pi ^ 2 / 6) := (hasSum_ite_eq 0 (2 : ℝ)).sub h2
  have hle : 2 - Real.pi ^ 2 / 6 ≤ (riemannZeta s).re := by
    refine hasSum_le (fun n => ?_) hb hre
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · rw [if_neg hn.ne', zero_sub, ← hnorm n]
      exact neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have hpi : Real.pi ^ 2 / 6 < 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  linarith

end OMA.Arxiv250907792H3

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H3 := by
  intro T
  have hpos := OMA.Arxiv250907792H3.re_zeta_pos
  have hne : ∀ t : ℝ, riemannZeta (2 + t * I) ≠ 0 := fun t h => by
    have := hpos t
    rw [h] at this
    simp at this
  have hne1 : ∀ t : ℝ, (2 + (t : ℂ) * I) ≠ 1 := fun t h => by
    have := congrArg Complex.re h
    norm_num at this
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (Complex.log (riemannZeta (2 + x * I))).im)
      (logDeriv riemannZeta (2 + t * I)).re t := by
    intro t
    have hz : HasDerivAt riemannZeta (deriv riemannZeta (2 + t * I)) (2 + t * I) :=
      (differentiableAt_riemannZeta (hne1 t)).hasDerivAt
    have hl : HasDerivAt (fun w : ℂ => 2 + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add 2
    have hc : HasDerivAt (fun w : ℂ => riemannZeta (2 + w * I))
        (deriv riemannZeta (2 + t * I) * I) (t : ℂ) := hz.comp (t : ℂ) hl
    have hslit : riemannZeta (2 + (t : ℂ) * I) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (hpos t))
    have hlog := (hc.clog hslit).comp_ofReal
    have him := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hlog
    have key : Complex.imCLM (deriv riemannZeta (2 + t * I) * I / riemannZeta (2 + t * I)) =
        (logDeriv riemannZeta (2 + t * I)).re := by
      rw [logDeriv_apply, Complex.imCLM_apply, mul_div_right_comm, Complex.mul_I_im]
    rw [key] at him
    exact him
  have hcont : Continuous (fun t : ℝ => (logDeriv riemannZeta (2 + t * I)).re) := by
    have han : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
      DifferentiableOn.analyticOnNhd
        (fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt)
        isOpen_compl_singleton
    have hd : ContinuousOn (deriv riemannZeta) {1}ᶜ := han.deriv.continuousOn
    have hzc : ContinuousOn riemannZeta {1}ᶜ := han.continuousOn
    have hpath : Continuous (fun t : ℝ => (2 : ℂ) + t * I) := by fun_prop
    have hmaps : ∀ t : ℝ, (2 : ℂ) + t * I ∈ ({1}ᶜ : Set ℂ) := fun t => hne1 t
    refine Complex.continuous_re.comp ?_
    simp only [logDeriv_apply]
    exact Continuous.div (hd.comp_continuous hpath hmaps) (hzc.comp_continuous hpath hmaps) hne
  have hint : IntervalIntegrable (fun t : ℝ => (logDeriv riemannZeta (2 + t * I)).re)
      MeasureTheory.volume 0 T := hcont.intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  have e : riemannZeta (2 + ((0 : ℝ) : ℂ) * I) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) + ((0 : ℝ) : ℂ) * I = 2 by simp, riemannZeta_two]
    push_cast
    ring
  rw [e, Complex.log_im, Complex.log_im, Complex.arg_ofReal_of_nonneg (by positivity), sub_zero]
  exact Complex.abs_arg_le_pi_div_two_iff.2 (hpos T).le
