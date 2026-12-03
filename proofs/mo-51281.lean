import OMAStatements.S_mo_51281

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_51281.main := by
  intro Ω mΩ μ _ R hR hint s hs
  let m := MeasurableSpace.comap R (inferInstance : MeasurableSpace ℝ)
  let Z := ∫ x, Real.exp (-R x) ∂μ
  let d (x : Ω) := Real.exp (-R x) / Z
  let g : Ω → ℝ := s.indicator (fun _ => 1)
  have hm : m ≤ mΩ := hR.comap_le
  have hRm : @Measurable Ω ℝ m _ R := measurable_iff_comap_le.mpr le_rfl
  have hdm : @Measurable Ω ℝ m _ d := (Real.measurable_exp.comp hRm.neg).div_const _
  have hd : Integrable d μ := hint.div_const _
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hs
  have hmul : d * g = s.indicator d := by
    funext x
    by_cases hx : x ∈ s <;> simp [g, hx]
  have hprod : Integrable (d * g) μ := by
    rw [hmul]
    exact hd.indicator hs
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (m := m) hdm.stronglyMeasurable hprod hg
  change (μ.tilted (fun x => -R x) s).toReal =
    ∫ x, condExp m μ g x ∂(μ.tilted (fun x => -R x))
  calc
    _ = ∫ x in s, d x ∂μ := by
      rw [tilted_apply_eq_ofReal_integral' (μ := μ) _ hs]
      exact ENNReal.toReal_ofReal (integral_nonneg (fun x => by
        change 0 ≤ Real.exp (-R x) / Z
        have hZ : 0 ≤ Z := integral_nonneg (fun _ => (Real.exp_pos _).le)
        exact div_nonneg (Real.exp_pos _).le hZ))
    _ = ∫ x, (d * g) x ∂μ := by rw [hmul, integral_indicator hs]
    _ = ∫ x, condExp m μ (d * g) x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, (d * condExp m μ g) x ∂μ := integral_congr_ae hpull
    _ = _ := by rw [integral_tilted] <;> rfl
