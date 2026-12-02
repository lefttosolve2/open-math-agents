import OMAStatements.S_mo_338042
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g hf hg hfk hgk
  set H : ℝ → ℝ := fun x => f (g x) with hHdef
  have hHk : ContDiff ℝ k H := hfk.comp hgk
  have hHp : Function.Periodic H (2 * Real.pi) := by
    intro x; simp only [hHdef, hg x]
  have hper : ∀ j : ℕ, Function.Periodic (iteratedDeriv j H) (2 * Real.pi) := by
    intro j
    induction j with
    | zero => simpa using hHp
    | succ j ih =>
      intro x
      rw [iteratedDeriv_succ]
      have e : (fun y => iteratedDeriv j H (y + 2 * Real.pi)) = iteratedDeriv j H := by
        funext y; exact ih y
      rw [← deriv_comp_add_const, e]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- step lemma
  have step : ∀ j : ℕ, j < k → ∀ n : ℕ, 0 < n →
      ‖OMA.S_mo_338042.coeff (fun x => ((iteratedDeriv j H x : ℝ) : ℂ)) n‖ * (n : ℝ) =
      ‖OMA.S_mo_338042.coeff (fun x => ((iteratedDeriv (j+1) H x : ℝ) : ℂ)) n‖ := by
    intro j hj n hn
    have hd : Differentiable ℝ (iteratedDeriv j H) :=
      hHk.differentiable_iteratedDeriv j (by exact_mod_cast hj)
    have hc : Continuous (iteratedDeriv (j+1) H) :=
      hHk.continuous_iteratedDeriv (j+1) (by exact_mod_cast hj)
    have hn' : ((n : ℤ)) ≠ 0 := by exact_mod_cast hn.ne'
    unfold OMA.S_mo_338042.coeff
    rw [fourierCoeffOn_of_hasDerivAt (f' := fun x => ((iteratedDeriv (j+1) H x : ℝ) : ℂ)) hpos hn']
    · have e2 : ((iteratedDeriv j H (2 * Real.pi) : ℝ) : ℂ) - ((iteratedDeriv j H 0 : ℝ) : ℂ) = 0 := by
        have := hper j 0
        rw [zero_add] at this
        rw [this, sub_self]
      rw [e2, mul_zero, zero_sub, norm_mul, norm_neg, norm_mul]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have : ‖(1 : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ))‖ *
          ‖(((2 * Real.pi - 0 : ℝ)) : ℂ)‖ * (n : ℝ) = 1 := by
        rw [norm_div, norm_one]
        simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
          Complex.norm_intCast, Real.norm_eq_abs, sub_zero]
        rw [abs_of_pos Real.pi_pos]
        push_cast
        rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ n), abs_two]
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
      calc _ = (‖(1 : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ))‖ *
          ‖(((2 * Real.pi - 0 : ℝ)) : ℂ)‖ * (n : ℝ)) *
          ‖fourierCoeffOn hpos (fun x => ((iteratedDeriv (j+1) H x : ℝ) : ℂ)) n‖ := by
            push_cast; ring
        _ = _ := by rw [this, one_mul]
    · intro x _
      have := (hd x).hasDerivAt
      rw [← iteratedDeriv_succ] at this
      exact this.ofReal_comp
    · exact (Complex.continuous_ofReal.comp hc).intervalIntegrable _ _
  have key : ∀ j : ℕ, j ≤ k → ∀ n : ℕ, 0 < n →
      (n : ℝ) ^ j * ‖OMA.S_mo_338042.coeff (fun x => (f (g x) : ℂ)) n‖ =
      ‖OMA.S_mo_338042.coeff (fun x => ((iteratedDeriv j H x : ℝ) : ℂ)) n‖ := by
    intro j
    induction j with
    | zero => intro _ n _; simp [hHdef]
    | succ j ih =>
      intro hj n hn
      rw [← step j (by omega) n hn, ← ih (by omega) n hn, pow_succ]
      ring
  -- Riemann-Lebesgue
  set G : ℝ → ℂ := fun x => ((iteratedDeriv k H x : ℝ) : ℂ) with hG
  have hGc : Continuous G := Complex.continuous_ofReal.comp (hHk.continuous_iteratedDeriv k le_rfl)
  set F : ℝ → ℂ := Set.indicator (Set.Ioc 0 (2 * Real.pi)) G with hF
  have hRL := Real.tendsto_integral_exp_smul_cocompact F
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop.atTop_div_const hpos).mono_right atTop_le_cocompact
  have hcoef : ∀ n : ℕ, OMA.S_mo_338042.coeff G n =
      (1 / (2 * Real.pi - 0) : ℝ) • ∫ v : ℝ, Real.fourierChar (-(v * ((n : ℝ) / (2 * Real.pi)))) • F v := by
    intro n
    unfold OMA.S_mo_338042.coeff
    rw [fourierCoeffOn_eq_integral]
    congr 1
    have e1 : (fun v : ℝ => Real.fourierChar (-(v * ((n : ℝ) / (2 * Real.pi)))) • F v) =
        Set.indicator (Set.Ioc 0 (2 * Real.pi))
          (fun v => Real.fourierChar (-(v * ((n : ℝ) / (2 * Real.pi)))) • G v) := by
      funext v
      simp only [hF, Set.indicator]
      split_ifs <;> simp
    rw [e1, MeasureTheory.integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hpos.le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
    simp only [fourier_coe_apply, Real.fourierChar_apply, Circle.smul_def]
    congr 1
    congr 1
    push_cast
    field_simp
    ring
  have hT : Tendsto (fun n : ℕ => OMA.S_mo_338042.coeff G n) atTop (𝓝 0) := by
    have := (hRL.comp hlim).const_smul ((1 / (2 * Real.pi - 0) : ℝ))
    rw [smul_zero] at this
    refine this.congr (fun n => ?_)
    rw [hcoef n]; rfl
  have hT2 := hT.norm
  rw [norm_zero] at hT2
  refine hT2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [key k le_rfl n hn]
