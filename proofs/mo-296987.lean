import OMAStatements.S_mo_296987

open OMA.S_mo_296987 Filter Topology MeasureTheory

namespace Mo296987Proof

noncomputable def F1 (z : ℝ) : ℝ :=
  -(Real.exp 1 ^ 2 / 2) * (z⁻¹ * (2 * (Real.log z)⁻¹ + (Real.log z ^ 2)⁻¹))

noncomputable def G (z : ℝ) : ℝ :=
  Real.exp 1 ^ 2 / 2 * (2 * Real.log (Real.log z) - 3 * (Real.log z)⁻¹ - (Real.log z ^ 2)⁻¹)

lemma hF1 (z : ℝ) (hz : 1 < z) : HasDerivAt F1 (z * ρ z) z := by
  have hz0 : z ≠ 0 := by positivity
  have hL : Real.log z ≠ 0 := (Real.log_pos hz).ne'
  have h1 : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz0
  have := ((hasDerivAt_inv hz0).mul (((h1.inv hL).const_mul 2).add
    ((h1.pow 2).inv (pow_ne_zero 2 hL)))).const_mul (-(Real.exp 1 ^ 2 / 2))
  refine this.congr_deriv ?_
  simp only [ρ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Pi.sub_apply]
  norm_num
  field_simp
  ring

lemma hG (z : ℝ) (hz : 1 < z) : HasDerivAt G (z ^ 2 * ρ z) z := by
  have hz0 : z ≠ 0 := by positivity
  have hL : Real.log z ≠ 0 := (Real.log_pos hz).ne'
  have h1 : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz0
  have := ((((h1.log hL).const_mul 2).sub ((h1.inv hL).const_mul 3)).sub
    ((h1.pow 2).inv (pow_ne_zero 2 hL))).const_mul (Real.exp 1 ^ 2 / 2)
  refine this.congr_deriv ?_
  simp only [ρ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Pi.sub_apply]
  norm_num
  field_simp
  ring

end Mo296987Proof

open Mo296987Proof

theorem OMA.solution : type_of% @OMA.S_mo_296987.main := by
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  constructor
  · have hI := integral_Ioi_of_hasDerivAt_of_nonneg' (g := F1) (g' := fun z => z * ρ z)
      (a := Real.exp 1) (l := 0)
      (fun x hx => hF1 x (lt_of_lt_of_le he1 hx))
      (fun x hx => by
        have hx1 : 1 < x := lt_trans he1 hx
        have hx0 : 0 < x := by linarith
        have hLp : 0 < Real.log x := Real.log_pos hx1
        simp only [ρ]
        positivity)
      (by
        have hl : Tendsto (fun z : ℝ => (Real.log z)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
        have hl2 : Tendsto (fun z : ℝ => (Real.log z ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop)
        have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul ((hl.const_mul 2).add hl2)).const_mul
          (-(Real.exp 1 ^ 2 / 2))
        rw [show (0:ℝ) = -(Real.exp 1 ^ 2 / 2) * (0 * (2 * 0 + 0)) by ring]
        exact this)
    rw [hI]
    simp only [F1, Real.log_exp]
    field_simp
    ring
  · intro hint
    have hlim := intervalIntegral_tendsto_integral_Ioi (Real.exp 1) hint tendsto_id
    have heq : ∀ᶠ b in atTop, G b - G (Real.exp 1) = ∫ x in Real.exp 1..id b, x ^ 2 * ρ x := by
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with b hb
      show G b - G (Real.exp 1) = ∫ x in Real.exp 1..b, x ^ 2 * ρ x
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro x hx
        rw [Set.uIcc_of_le hb] at hx
        exact hG x (lt_of_lt_of_le he1 hx.1)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
        exact hint.mono_set Set.Ioc_subset_Ioi_self
    have hl : Tendsto (fun z : ℝ => (Real.log z)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hl2 : Tendsto (fun z : ℝ => (Real.log z ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop)
    have hll : Tendsto (fun z : ℝ => 2 * Real.log (Real.log z)) atTop atTop :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop (by norm_num)
    have hsum : Tendsto (fun z : ℝ => 2 * Real.log (Real.log z) - 3 * (Real.log z)⁻¹
        - (Real.log z ^ 2)⁻¹) atTop atTop := by
      have := hll.atTop_add ((hl.const_mul (-3)).add (hl2.const_mul (-1)))
      refine this.congr (fun z => ?_)
      ring
    have hG' : Tendsto (fun b => G b - G (Real.exp 1)) atTop atTop := by
      have := (hsum.const_mul_atTop (by positivity : (0 : ℝ) < Real.exp 1 ^ 2 / 2)).atTop_add
        (tendsto_const_nhds (x := -G (Real.exp 1)))
      refine this.congr (fun z => ?_)
      simp only [G]
      ring
    exact not_tendsto_nhds_of_tendsto_atTop (hG'.congr' heq) _ hlim
