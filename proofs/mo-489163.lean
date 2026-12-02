import OMAStatements.S_mo_489163

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hid hab
  let U : Ω → ℝ := fun ω => max (X ω) (Y ω)
  let V : Ω → ℝ := fun ω => a * X ω + b * Y ω
  have hVU_le : ∀ᵐ ω ∂μ, V ω ≤ U ω := by
    filter_upwards [hnn] with ω ⟨hX, hY⟩
    have hmaxX : X ω ≤ U ω := le_max_left _ _
    have hmaxY : Y ω ≤ U ω := le_max_right _ _
    have hmax_nn : 0 ≤ U ω := le_trans hX hmaxX
    dsimp [V]
    nlinarith
  have hatan_le : ∀ᵐ ω ∂μ, Real.arctan (V ω) ≤ Real.arctan (U ω) := by
    filter_upwards [hVU_le] with ω hω
    exact Real.arctan_strictMono.monotone hω
  have hU_int : Integrable (fun ω => Real.arctan (U ω)) μ := by
    refine Integrable.of_bound
      (Real.continuous_arctan.measurable.comp_aemeasurable hid.aemeasurable_fst).aestronglyMeasurable
      (Real.pi / 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have hV_int : Integrable (fun ω => Real.arctan (V ω)) μ := by
    refine Integrable.of_bound
      (Real.continuous_arctan.measurable.comp_aemeasurable hid.aemeasurable_snd).aestronglyMeasurable
      (Real.pi / 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have hint_eq : ∫ ω, Real.arctan (U ω) ∂μ = ∫ ω, Real.arctan (V ω) ∂μ :=
    (hid.comp Real.continuous_arctan.measurable).integral_eq
  have hdiff_zero : ∫ ω, (Real.arctan (U ω) - Real.arctan (V ω)) ∂μ = 0 := by
    rw [integral_sub hU_int hV_int, hint_eq, sub_self]
  have hdiff_nn : 0 ≤ᵐ[μ] fun ω => Real.arctan (U ω) - Real.arctan (V ω) := by
    filter_upwards [hatan_le] with ω hω
    exact sub_nonneg.mpr hω
  have hdiff_ae : (fun ω => Real.arctan (U ω) - Real.arctan (V ω)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hU_int.sub hV_int)).mp hdiff_zero
  have hVU_eq : V =ᵐ[μ] U := by
    filter_upwards [hdiff_ae] with ω hω
    have heq : Real.arctan (U ω) = Real.arctan (V ω) := sub_eq_zero.mp hω
    exact (Real.arctan_strictMono.injective heq).symm
  constructor
  · filter_upwards [hnn, hVU_eq] with ω ⟨hX, hY⟩ hω
    change a * X ω + b * Y ω = max (X ω) (Y ω) at hω
    rcases le_total (X ω) (Y ω) with hXY | hYX
    · rw [max_eq_right hXY] at hω
      nlinarith
    · rw [max_eq_left hYX] at hω
      nlinarith
  · intro hlt
    filter_upwards [hnn, hVU_eq] with ω ⟨hX, hY⟩ hω
    change a * X ω + b * Y ω = max (X ω) (Y ω) at hω
    show X ω = 0
    rcases le_total (X ω) (Y ω) with hXY | hYX
    · rw [max_eq_right hXY] at hω
      nlinarith
    · rw [max_eq_left hYX] at hω
      nlinarith
