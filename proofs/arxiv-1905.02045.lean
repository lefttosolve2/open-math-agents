import OMAStatements.S_arxiv_1905_02045

/-!
# Proof of arxiv-1905.02045

Proves the integral identity of Bettin--Drappeau Lemma 2: for `ω ∈ ℂ \ (-∞, 1]`,
`∫ t in Set.Ioi 0, 1 / (ω * exp(2πt) - 1) = -1 / (2π) * Complex.log (1 - ω⁻¹)`.
The antiderivative `(1 / (2π)) * Complex.log (1 - ω⁻¹ * exp(-2πt))` keeps its argument in
`Complex.slitPlane` for all `t ≥ 0`, tends to `0` as `t → +∞`, and is verified via
`MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'`.
-/

namespace OMA.P_arxiv_1905_02045

open Filter MeasureTheory Set Topology

private noncomputable def argFn (ω : ℂ) (t : ℝ) : ℂ :=
  1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)

private lemma argFn_mem_slitPlane {ω : ℂ} (hω : ∀ x : ℝ, x ≤ 1 → ω ≠ (x : ℂ))
    {t : ℝ} (ht : 0 ≤ t) : argFn ω t ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  rcases h with ⟨hre, him⟩
  have hω0 : ω ≠ 0 := by simpa using hω 0 (by norm_num)
  set r : ℝ := 1 - (argFn ω t).re
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hrpos : 0 < r := by linarith
  have harg_eq : argFn ω t = ((1 - r : ℝ) : ℂ) := by
    apply Complex.ext
    · dsimp [r]; simp
    · simpa using him
  have heq : ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) = (r : ℂ) := by
    have h1 : 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) = 1 - (r : ℂ) := by
      simpa [argFn, Complex.ofReal_sub, Complex.ofReal_one] using harg_eq
    linear_combination -h1
  have hexp_ne : (Real.exp (-2 * Real.pi * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  have hω_eq : ω = ((Real.exp (-2 * Real.pi * t) / r : ℝ) : ℂ) := by
    have hinv : ω⁻¹ = (r : ℂ) / (Real.exp (-2 * Real.pi * t) : ℂ) :=
      eq_div_of_mul_eq hexp_ne heq
    calc
      ω = (ω⁻¹)⁻¹ := (inv_inv ω).symm
      _ = ((r : ℂ) / (Real.exp (-2 * Real.pi * t) : ℂ))⁻¹ := by rw [hinv]
      _ = (Real.exp (-2 * Real.pi * t) : ℂ) / (r : ℂ) := inv_div _ _
      _ = ((Real.exp (-2 * Real.pi * t) / r : ℝ) : ℂ) := by push_cast; rfl
  have hexp_le : Real.exp (-2 * Real.pi * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  have hle : Real.exp (-2 * Real.pi * t) / r ≤ 1 :=
    (div_le_one hrpos).mpr (hexp_le.trans hr1)
  exact hω (Real.exp (-2 * Real.pi * t) / r) hle hω_eq

private lemma denom_ne_zero {ω : ℂ} (hω : ∀ x : ℝ, x ≤ 1 → ω ≠ (x : ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 ≠ 0 := by
  intro hzero
  have hslit := argFn_mem_slitPlane hω ht
  have hω0 : ω ≠ 0 := by simpa using hω 0 (by norm_num)
  have hexp : Real.exp (-2 * Real.pi * t) = (Real.exp (2 * Real.pi * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hmul : ω * (Real.exp (2 * Real.pi * t) : ℂ) = 1 := sub_eq_zero.mp hzero
  have harg0 : argFn ω t = 0 := by
    dsimp [argFn]
    rw [hexp, Complex.ofReal_inv]
    have h1 : (Real.exp (2 * Real.pi * t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    calc
      1 - ω⁻¹ * (Real.exp (2 * Real.pi * t) : ℂ)⁻¹
        = 1 - (ω * (Real.exp (2 * Real.pi * t) : ℂ))⁻¹ := by rw [mul_inv_rev, mul_comm]
      _ = 1 - 1⁻¹ := by rw [hmul]
      _ = 0 := by norm_num
  rw [harg0, Complex.mem_slitPlane_iff] at hslit
  norm_num at hslit

end OMA.P_arxiv_1905_02045

open OMA.S_arxiv_1905_02045 OMA.P_arxiv_1905_02045 Filter MeasureTheory Set Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02045.main := by
  intro ω hω
  have hω0 : ω ≠ 0 := by simpa using hω 0 (by norm_num)
  let G : ℝ → ℂ := fun t => (1 / (2 * (Real.pi : ℂ))) * Complex.log (argFn ω t)
  let f : ℝ → ℂ := fun t => 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt G (f t) t := by
    intro t ht
    have hslit := argFn_mem_slitPlane hω ht
    have hlin : HasDerivAt (fun s : ℝ => (-2 * Real.pi) * s) (-2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * Real.pi)
    have hexpR : HasDerivAt (fun s : ℝ => Real.exp (-2 * Real.pi * s))
        (Real.exp (-2 * Real.pi * t) * (-2 * Real.pi)) t :=
      (Real.hasDerivAt_exp _).comp t hlin
    have hexpC : HasDerivAt (fun s : ℝ => (Real.exp (-2 * Real.pi * s) : ℂ))
        ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ) t :=
      hexpR.ofReal_comp
    have harg : HasDerivAt (argFn ω)
        (-ω⁻¹ * ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ)) t := by
      have hsub := (hasDerivAt_const t (1 : ℂ)).sub (hexpC.const_mul ω⁻¹)
      refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun s : ℝ => Complex.log (argFn ω s))
        ((-ω⁻¹ * ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ)) *
          (argFn ω t)⁻¹) t :=
      (Complex.hasDerivAt_log hslit).scomp t harg
    have hG : HasDerivAt G
        ((1 / (2 * (Real.pi : ℂ))) *
          ((-ω⁻¹ * ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ)) *
            (argFn ω t)⁻¹)) t :=
      hlog.const_mul (1 / (2 * (Real.pi : ℂ)))
    convert hG using 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdenom := denom_ne_zero hω ht
    have harg_ne : argFn ω t ≠ 0 := by
      intro h0
      rw [h0, Complex.mem_slitPlane_iff] at hslit
      norm_num at hslit
    have hexp_inv : (Real.exp (-2 * Real.pi * t) : ℂ) * (Real.exp (2 * Real.pi * t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      norm_num
    have hkey : (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1) *
        (ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)) = argFn ω t := by
      dsimp [argFn]
      calc
        (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1) *
            (ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))
          = (ω * ω⁻¹) * ((Real.exp (-2 * Real.pi * t) : ℂ) * (Real.exp (2 * Real.pi * t) : ℂ)) -
              ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) := by ring
        _ = 1 * 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) := by
              rw [mul_inv_cancel₀ hω0, hexp_inv]
        _ = 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) := by ring
    dsimp [f]
    have hmulC : ((Real.exp (-2 * Real.pi * t) * (-2 * Real.pi) : ℝ) : ℂ) =
        (Real.exp (-2 * Real.pi * t) : ℂ) * (-2 * (Real.pi : ℂ)) := by
      push_cast; rfl
    rw [hmulC, div_eq_iff hdenom]
    symm
    calc
      (1 / (2 * (Real.pi : ℂ)) *
          (-ω⁻¹ * ((Real.exp (-2 * Real.pi * t) : ℂ) * (-2 * (Real.pi : ℂ))) *
            (argFn ω t)⁻¹)) * (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)
        = ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) *
            (((ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1) *
              (ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))) * (argFn ω t)⁻¹) := by ring
      _ = 1 * (argFn ω t * (argFn ω t)⁻¹) := by rw [div_self (mul_ne_zero (by norm_num) hpi), hkey]
      _ = 1 := by rw [mul_inv_cancel₀ harg_ne, one_mul]
  have hlin_bot : Tendsto (fun t : ℝ => -2 * Real.pi * t) atTop atBot := by
    have hc : (-2 * Real.pi : ℝ) < 0 := by linarith [Real.pi_pos]
    rw [Filter.tendsto_atBot]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (b / (-2 * Real.pi))] with t ht
    have hmul : -2 * Real.pi * t ≤ -2 * Real.pi * (b / (-2 * Real.pi)) :=
      mul_le_mul_of_nonpos_left ht hc.le
    linarith [mul_div_cancel₀ b hc.ne]
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hexp_zero : Tendsto (fun t : ℝ => Real.exp (-2 * Real.pi * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin_bot
    have harg_one : Tendsto (argFn ω) atTop (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun t : ℝ => (Real.exp (-2 * Real.pi * t) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hexp_zero
      have h2 := (tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := ω⁻¹)).mul h1)
      rw [mul_zero, sub_zero] at h2
      exact h2
    have hlog_zero : Tendsto (fun t : ℝ => Complex.log (argFn ω t)) atTop (𝓝 0) := by
      have hc : ContinuousAt Complex.log (1 : ℂ) :=
        (Complex.hasDerivAt_log (by simp [Complex.mem_slitPlane_iff] : (1 : ℂ) ∈ Complex.slitPlane)).continuousAt
      have hcomp := hc.tendsto.comp harg_one
      rw [Complex.log_one] at hcomp
      exact hcomp
    have hlim_aux := (tendsto_const_nhds (x := (1 / (2 * (Real.pi : ℂ))))).mul hlog_zero
    rw [mul_zero] at hlim_aux
    exact hlim_aux
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    have hnorm_zero : Tendsto (fun t : ℝ => ‖ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)‖)
        atTop (𝓝 0) := by
      have hprod : Tendsto (fun t : ℝ => ‖ω⁻¹‖ * Real.exp (-2 * Real.pi * t)) atTop (𝓝 0) := by
        have h0 := (tendsto_const_nhds (x := ‖ω⁻¹‖)).mul (Real.tendsto_exp_atBot.comp hlin_bot)
        rw [mul_zero] at h0
        exact h0
      refine hprod.congr fun t => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    obtain ⟨T0, hT0⟩ := (hnorm_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    let T : ℝ := max 0 T0
    have hT_nonneg : 0 ≤ T := le_max_left 0 T0
    have hcont_f : ContinuousOn f (Set.Icc 0 T) := by
      intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.div continuousAt_const ?_ (denom_ne_zero hω ht.1)
      exact (continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt).comp
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)))).sub
        continuousAt_const
    have hint_left : IntegrableOn f (Set.Ioc 0 T) :=
      hcont_f.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_dom : IntegrableOn (fun t : ℝ => 2 * ‖ω⁻¹‖ * Real.exp (-2 * Real.pi * t))
        (Set.Ioi T) :=
      (integrableOn_exp_mul_Ioi (by nlinarith [Real.pi_pos] : -2 * Real.pi < 0) T).const_mul _
    have hint_right : IntegrableOn f (Set.Ioi T) := by
      refine hint_dom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.div continuousAt_const ?_
          (denom_ne_zero hω (hT_nonneg.trans (le_of_lt ht)))
        exact (continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt).comp
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)))).sub
          continuousAt_const
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hT0_le : T0 ≤ t := (le_max_right 0 T0).trans (le_of_lt ht)
        have hsmall : ‖ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)‖ ≤ 1 / 2 := (hT0 t hT0_le).le
        have harg_lb : 1 / 2 ≤ ‖argFn ω t‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))
          simp only [norm_one] at htri
          dsimp [argFn]
          linarith
        have harg_pos : 0 < ‖argFn ω t‖ := by linarith
        have hexp_inv : (Real.exp (-2 * Real.pi * t) : ℂ) * (Real.exp (2 * Real.pi * t) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          norm_num
        have hkey : (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1) *
            (ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)) = argFn ω t := by
          dsimp [argFn]
          calc
            (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1) *
                (ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ))
              = (ω * ω⁻¹) * ((Real.exp (-2 * Real.pi * t) : ℂ) * (Real.exp (2 * Real.pi * t) : ℂ)) -
                  ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) := by ring
            _ = 1 * 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) := by
                  rw [mul_inv_cancel₀ hω0, hexp_inv]
            _ = 1 - ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ) := by ring
        have hf_eq : f t = (ω⁻¹ * (Real.exp (-2 * Real.pi * t) : ℂ)) / argFn ω t := by
          dsimp [f]
          have harg_ne : argFn ω t ≠ 0 := norm_ne_zero_iff.mp harg_pos.ne'
          rw [eq_div_iff harg_ne, ← hkey, one_div, inv_mul_cancel_left₀ (denom_ne_zero hω (hT_nonneg.trans (le_of_lt ht)))]
        rw [hf_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc
          ‖ω⁻¹‖ * Real.exp (-2 * Real.pi * t) / ‖argFn ω t‖
            ≤ ‖ω⁻¹‖ * Real.exp (-2 * Real.pi * t) / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) harg_lb
          _ = 2 * ‖ω⁻¹‖ * Real.exp (-2 * Real.pi * t) := by ring
    refine (hint_left.union hint_right).mono_set fun t ht => ?_
    rcases le_or_gt t T with hle | hgt
    · exact Or.inl ⟨ht, hle⟩
    · exact Or.inr hgt
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hderiv t ht) hint hlim
  rw [hI]
  dsimp [G, argFn]
  simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, zero_sub]
  ring
