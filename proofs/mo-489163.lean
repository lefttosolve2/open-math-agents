import OMAStatements.S_mo_489163
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnonneg hid hab
  let U : Ω → ℝ := fun ω => max (X ω) (Y ω)
  let V : Ω → ℝ := fun ω => a * X ω + b * Y ω
  have hid_arc : IdentDistrib (Real.arctan ∘ U) (Real.arctan ∘ V) μ μ :=
    hid.comp Real.continuous_arctan.measurable
  have harc_bd : ∀ t : ℝ, ‖Real.arctan t‖ ≤ Real.pi / 2 := fun t => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  have hU_int : Integrable (Real.arctan ∘ U) μ :=
    Integrable.of_bound hid_arc.aemeasurable_fst.aestronglyMeasurable (Real.pi / 2)
      (Filter.Eventually.of_forall fun ω => harc_bd (U ω))
  have hV_int : Integrable (Real.arctan ∘ V) μ :=
    Integrable.of_bound hid_arc.aemeasurable_snd.aestronglyMeasurable (Real.pi / 2)
      (Filter.Eventually.of_forall fun ω => harc_bd (V ω))
  have hle_ae : ∀ᵐ ω ∂μ, V ω ≤ U ω := by
    filter_upwards [hnonneg] with ω ⟨hX, hY⟩
    have hXU : X ω ≤ U ω := le_max_left _ _
    have hYU : Y ω ≤ U ω := le_max_right _ _
    have hU0 : 0 ≤ U ω := le_trans hX hXU
    dsimp [V]
    nlinarith
  have hdiff_nonneg : 0 ≤ᵐ[μ] fun ω => Real.arctan (U ω) - Real.arctan (V ω) := by
    filter_upwards [hle_ae] with ω hle
    exact sub_nonneg.mpr (Real.arctan_strictMono.monotone hle)
  have hint_zero : ∫ ω, (Real.arctan (U ω) - Real.arctan (V ω)) ∂μ = 0 := by
    change ∫ ω, ((Real.arctan ∘ U) ω - (Real.arctan ∘ V) ω) ∂μ = 0
    rw [integral_sub hU_int hV_int]
    exact sub_eq_zero.mpr hid_arc.integral_eq
  have hdiff_zero : (fun ω => Real.arctan (U ω) - Real.arctan (V ω)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hU_int.sub hV_int)).mp hint_zero
  have hUV_eq : ∀ᵐ ω ∂μ, U ω = V ω := by
    filter_upwards [hdiff_zero] with ω hω
    exact Real.arctan_strictMono.injective (sub_eq_zero.mp hω)
  constructor
  · filter_upwards [hnonneg, hUV_eq] with ω ⟨hX, hY⟩ heq
    have hXU : X ω ≤ U ω := le_max_left _ _
    have hYU : Y ω ≤ U ω := le_max_right _ _
    have hU0 : 0 ≤ U ω := le_trans hX hXU
    have hcomb : a * (U ω - X ω) + b * (U ω - Y ω) + (1 - a - b) * U ω = 0 := by
      dsimp [V] at heq
      linarith
    have h1 : 0 ≤ a * (U ω - X ω) := mul_nonneg ha.le (sub_nonneg.mpr hXU)
    have h2 : 0 ≤ b * (U ω - Y ω) := mul_nonneg hb.le (sub_nonneg.mpr hYU)
    have h3 : 0 ≤ (1 - a - b) * U ω := mul_nonneg (by linarith) hU0
    have hXeq : U ω - X ω = 0 := by nlinarith
    have hYeq : U ω - Y ω = 0 := by nlinarith
    linarith
  · intro hab_lt
    filter_upwards [hnonneg, hUV_eq] with ω ⟨hX, hY⟩ heq
    have hXU : X ω ≤ U ω := le_max_left _ _
    have hYU : Y ω ≤ U ω := le_max_right _ _
    have hU0 : 0 ≤ U ω := le_trans hX hXU
    have hcomb : a * (U ω - X ω) + b * (U ω - Y ω) + (1 - a - b) * U ω = 0 := by
      dsimp [V] at heq
      linarith
    have h1 : 0 ≤ a * (U ω - X ω) := mul_nonneg ha.le (sub_nonneg.mpr hXU)
    have h2 : 0 ≤ b * (U ω - Y ω) := mul_nonneg hb.le (sub_nonneg.mpr hYU)
    have hUeq : U ω = 0 := by nlinarith
    change X ω = 0
    linarith
