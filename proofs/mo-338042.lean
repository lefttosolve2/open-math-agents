import OMAStatements.S_mo_338042

open OMA.S_mo_338042 Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff

private lemma coeff_decay (f : ℝ → ℂ) :
    Tendsto (fun n : ℕ => coeff f n) atTop (𝓝 0) := by
  let P := 2 * Real.pi
  have hp : 0 < P := by dsimp [P]; positivity
  let F := (Ioc 0 P).indicator f
  have hfreq : Tendsto (fun n : ℕ => (n : ℝ) / P) atTop (cocompact ℝ) :=
    (by
      simp only [div_eq_mul_inv]
      exact ((tendsto_mul_const_atTop_of_pos (inv_pos.mpr hp)).2
        tendsto_natCast_atTop_atTop).mono_right atTop_le_cocompact)
  have h := (tendsto_const_nhds (x := (1 / P : ℝ))).smul
    ((Real.zero_at_infty_fourier F).comp hfreq)
  rw [smul_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  change (1 / P : ℝ) • 𝓕 F ((n : ℝ) / P) = coeff f n
  rw [coeff, fourierCoeffOn_eq_integral, Real.fourier_real_eq_integral_exp_smul, sub_zero,
    intervalIntegral.integral_of_le hp.le, ← integral_indicator measurableSet_Ioc]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Ioc 0 P
  · simp only [F, indicator_of_mem hx, fourier_coe_apply]
    congr 2
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [P]
    push_cast
    field_simp [hπ]
  · simp [F, hx]

private lemma decay (k : ℕ) (f : ℝ → ℂ)
    (hp : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ k f) :
    Tendsto (fun n : ℕ => (Complex.I * (n : ℂ)) ^ k * coeff f n) atTop (𝓝 0) := by
  induction k generalizing f with
  | zero => simpa using coeff_decay f
  | succ k ih =>
    have hf' := contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((k : ℕ∞ω) + 1) f by
      exact_mod_cast hf)
    have hper : Function.Periodic (deriv f) (2 * Real.pi) := by
      intro x
      rw [← deriv_comp_add_const, show (fun y => f (y + 2 * Real.pi)) = f from funext hp]
    refine (ih (deriv f) hper hf'.2.2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    have ht : 0 < 2 * Real.pi := by positivity
    have he := fourierCoeffOn_of_hasDerivAt ht hnZ
      (fun x _ => (hf'.1 x).hasDerivAt) (hf'.2.2.continuous.intervalIntegrable _ _)
    have hend : f (2 * Real.pi) = f 0 := by simpa using hp 0
    have heCoeff : fourierCoeffOn ht (deriv f) (n : ℤ) = coeff (deriv f) n := rfl
    rw [heCoeff] at he
    simp only [hend, sub_self, mul_zero, zero_sub, Int.cast_natCast] at he
    change coeff f n = _ at he
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hrec : Complex.I * (n : ℂ) * coeff f n = coeff (deriv f) n := by
      rw [he]
      push_cast
      field_simp [hπ, hnc, Complex.I_ne_zero]
      ring
    rw [pow_succ, mul_assoc, hrec]

theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g _ hg hf hd
  let F (x : ℝ) : ℂ := f (g x)
  have hp : Function.Periodic F (2 * Real.pi) := fun x => by simp only [F, hg x]
  have hc : ContDiff ℝ k F := Complex.ofRealCLM.contDiff.comp (hf.comp hd)
  simpa [norm_mul, norm_pow, F] using (decay k F hp hc).norm
