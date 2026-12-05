import OMAStatements.S_mo_277956

open MeasureTheory Filter Set intervalIntegral OMA.S_mo_277956
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  let e (t : ℝ) := Real.exp (-t)
  let f (t : ℝ) := e t / t
  have he : Continuous e := Real.continuous_exp.comp continuous_neg
  have hfm : Measurable f := he.measurable.div measurable_id
  have hI (x : ℝ) (hx : 0 < x) : IntegrableOn f (Ioi x) := by
    apply ((integrableOn_exp_neg_Ioi x).const_mul x⁻¹).mono hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : x < t := ht
    have hh : 0 ≤ f t := div_nonneg (Real.exp_pos _).le (hx.trans ht').le
    have hk : 0 ≤ x⁻¹ * e t := mul_nonneg (inv_pos.mpr hx).le (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hh, Real.norm_of_nonneg hk, mul_comm]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hx ht'.le
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt E1 (-f x) x := by
    have hf : ContinuousAt f x := he.continuousAt.div continuousAt_id hx.ne'
    have hd : HasDerivAt (fun y : ℝ => ∫ t in x..y, f t) (f x) x :=
      integral_hasDerivAt_right (IntervalIntegrable.refl) (hfm.stronglyMeasurable.stronglyMeasurableAtFilter)
        hf
    apply (hd.const_sub (E1 x)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    have heq := integral_Ioi_sub_Ioi' (hI x hx) (hI y hy)
    change E1 x - E1 y = _ at heq
    linarith
  let g (x : ℝ) := E1 x - e x
  have hG (x : ℝ) (hx : 0 < x) : HasDerivAt g (e x * (1 - 1 / x)) x := by
    have hh : HasDerivAt e (-e x) x := by simpa [e] using (hasDerivAt_neg x).exp
    have hd : HasDerivAt g (-f x - -e x) x := (hD x hx).sub hh
    convert hd using 1
    unfold f
    ring
  have hneg (x : ℝ) (hx : 1 ≤ x) : g x < 0 := by
    let j (t : ℝ) := e t - f t
    have hj (t : ℝ) (ht : t ∈ Ioi x) : 0 < j t := by
      have ht1 : 1 < t := hx.trans_lt ht
      have hh : e t / t < e t := (div_lt_iff₀ (zero_lt_one.trans ht1)).mpr
        (lt_mul_of_one_lt_right (Real.exp_pos _) ht1)
      exact sub_pos.mpr hh
    have hi : IntegrableOn j (Ioi x) :=
      (integrableOn_exp_neg_Ioi x).sub (hI x (zero_lt_one.trans_le hx))
    have hae : 0 ≤ᵐ[volume.restrict (Ioi x)] j := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hj t ht).le
    have hp := (setIntegral_pos_iff_support_of_nonneg_ae hae hi).mpr (by
      rw [inter_eq_self_of_subset_right (show Ioi x ⊆ Function.support j from
        fun t ht => (hj t ht).ne')]
      simp)
    rw [integral_sub (integrableOn_exp_neg_Ioi x) (hI x (zero_lt_one.trans_le hx)),
      integral_exp_neg_Ioi] at hp
    change 0 < e x - E1 x at hp
    exact sub_neg.mpr (sub_pos.mp hp)
  have hanti : StrictAntiOn g (Ioo 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun x hx => (hG x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hG x hx.1).deriv]
      apply mul_neg_of_pos_of_neg (Real.exp_pos _)
      exact sub_neg.mpr ((lt_div_iff₀ hx.1).mpr (by simpa using hx.2))
  have hcut (x : ℝ) (hx : 0 < x) (h : E1 x = e x) : x ∈ Ioo 0 1 := by
    refine ⟨hx, ?_⟩
    by_contra! h'
    exact (hneg x h').ne (sub_eq_zero.mpr h)
  constructor
  · intro x₀ hx₀ h₀ x hx
    have hx₀' := hcut x₀ hx₀ h₀
    have hz : g x₀ = 0 := sub_eq_zero.mpr h₀
    let Y (z : ℝ) := z * E1 z
    have hY (z : ℝ) (hz : 0 < z) : HasDerivAt Y (g z) z := by
      have hd : HasDerivAt Y (1 * E1 z + z * (-f z)) z :=
        (hasDerivAt_id z).mul (hD z hz)
      convert hd using 1
      change E1 z - e z = 1 * E1 z + z * (-(e z / z))
      field_simp [hz.ne']
      ring
    have hcY : ContinuousOn Y (Ioi 0) :=
      fun z hz => (hY z hz).continuousAt.continuousWithinAt
    rcases le_or_gt x x₀ with h | h
    · have hm : MonotoneOn Y (Icc x x₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (hcY.mono fun z hz' => hx.trans_le hz'.1)
        · intro z hz'
          rw [interior_Icc] at hz'
          exact (hY z (hx.trans hz'.1)).differentiableAt.differentiableWithinAt
        · intro z hz'
          rw [interior_Icc] at hz'
          rw [(hY z (hx.trans hz'.1)).deriv, ← hz]
          exact (hanti ⟨hx.trans hz'.1,hz'.2.trans hx₀'.2⟩ hx₀' hz'.2).le
      exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    · have hm : AntitoneOn Y (Icc x₀ x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (hcY.mono fun z hz' => hx₀.trans_le hz'.1)
        · intro z hz'
          rw [interior_Icc] at hz'
          exact (hY z (hx₀.trans hz'.1)).differentiableAt.differentiableWithinAt
        · intro z hz'
          rw [interior_Icc] at hz'
          rw [(hY z (hx₀.trans hz'.1)).deriv]
          by_cases hlt : z < 1
          · rw [← hz]
            exact (hanti hx₀' ⟨hx₀.trans hz'.1,hlt⟩ hz'.1).le
          · exact (hneg z (le_of_not_gt hlt)).le
      exact hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h.le
  · intro x₀ x₁ hx₀ hx₁ h₀ h₁
    apply hanti.injOn (hcut x₀ hx₀ h₀) (hcut x₁ hx₁ h₁)
    exact (sub_eq_zero.mpr h₀).trans (sub_eq_zero.mpr h₁).symm
