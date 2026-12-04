import OMAStatements.S_mo_489163

-- Credit: @Oceanswave

/-!
# Equality of laws forces almost-sure equality in `max(X, Y) =^d a X + b Y` (MO 489163)

Since `X, Y ≥ 0` a.e. and `a, b > 0` with `a + b ≤ 1`, we have `a X + b Y ≤ max X Y` a.e.
Composing with the bounded strictly increasing measurable map `Real.arctan` preserves
identically distributed laws and yields integrable random variables with equal expectations.
Hence `Real.arctan (max X Y) - Real.arctan (a X + b Y)` is nonnegative a.e. with zero integral,
so `max X Y = a X + b Y` a.e. Pointwise algebra then forces `X = Y` a.e., and when `a + b < 1`,
also `X = 0` a.e.
-/

namespace OMA.P_mo_489163

open MeasureTheory ProbabilityTheory

lemma ae_eq_of_le_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {U V : Ω → ℝ}
    (hle : ∀ᵐ ω ∂μ, V ω ≤ U ω) (hid : IdentDistrib U V μ μ) :
    U =ᵐ[μ] V := by
  have hid_arc : IdentDistrib (Real.arctan ∘ U) (Real.arctan ∘ V) μ μ :=
    hid.comp Real.continuous_arctan.measurable
  have hbound : ∀ x : ℝ, ‖Real.arctan x‖ ≤ Real.pi / 2 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan x), le_of_lt (Real.arctan_lt_pi_div_two x)⟩
  have hU_int : Integrable (Real.arctan ∘ U) μ :=
    (integrable_const (Real.pi / 2)).mono' hid_arc.aestronglyMeasurable_fst
      (Filter.Eventually.of_forall fun ω => hbound (U ω))
  have hV_int : Integrable (Real.arctan ∘ V) μ :=
    (integrable_const (Real.pi / 2)).mono' hid_arc.symm.aestronglyMeasurable_fst
      (Filter.Eventually.of_forall fun ω => hbound (V ω))
  have hdiff_nonneg : (0 : Ω → ℝ) ≤ᵐ[μ] fun ω => Real.arctan (U ω) - Real.arctan (V ω) := by
    filter_upwards [hle] with ω hω
    exact sub_nonneg.mpr (Real.arctan_mono hω)
  have hdiff_int : Integrable (fun ω => Real.arctan (U ω) - Real.arctan (V ω)) μ :=
    hU_int.sub hV_int
  have hdiff_int_eq : ∫ ω, (Real.arctan (U ω) - Real.arctan (V ω)) ∂μ = 0 := by
    change ∫ ω, ((Real.arctan ∘ U) ω - (Real.arctan ∘ V) ω) ∂μ = 0
    rw [integral_sub hU_int hV_int]
    exact sub_eq_zero.mpr hid_arc.integral_eq
  have hzero : (fun ω => Real.arctan (U ω) - Real.arctan (V ω)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_int_eq
  filter_upwards [hzero] with ω hω
  exact Real.arctan_injective (sub_eq_zero.mp hω)

end OMA.P_mo_489163

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnonneg hid hab
  have hle : ∀ᵐ ω ∂μ, a * X ω + b * Y ω ≤ max (X ω) (Y ω) := by
    filter_upwards [hnonneg] with ω ⟨hX, _⟩
    have hm : 0 ≤ max (X ω) (Y ω) := le_trans hX (le_max_left _ _)
    have h1 : a * X ω ≤ a * max (X ω) (Y ω) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le
    have h2 : b * Y ω ≤ b * max (X ω) (Y ω) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le
    have h3 : (a + b) * max (X ω) (Y ω) ≤ max (X ω) (Y ω) := mul_le_of_le_one_left hm hab
    linarith [add_mul a b (max (X ω) (Y ω))]
  have heq := OMA.P_mo_489163.ae_eq_of_le_of_identDistrib μ hle hid
  have hXY_eq : X =ᵐ[μ] Y := by
    filter_upwards [hnonneg, heq] with ω ⟨hX, hY⟩ hω
    rcases le_total (X ω) (Y ω) with hXY | hYX
    · rw [max_eq_right hXY] at hω
      have h3 : (a + b) * Y ω ≤ Y ω := mul_le_of_le_one_left hY hab
      have h4 : a * X ω ≤ a * Y ω := mul_le_mul_of_nonneg_left hXY ha.le
      have h5 : a * X ω = a * Y ω := by linarith [add_mul a b (Y ω)]
      exact mul_left_cancel₀ ha.ne' h5
    · rw [max_eq_left hYX] at hω
      have h3 : (a + b) * X ω ≤ X ω := mul_le_of_le_one_left hX hab
      have h4 : b * Y ω ≤ b * X ω := mul_le_mul_of_nonneg_left hYX hb.le
      have h5 : b * Y ω = b * X ω := by linarith [add_mul a b (X ω)]
      exact (mul_left_cancel₀ hb.ne' h5).symm
  refine ⟨hXY_eq, fun hlt => ?_⟩
  filter_upwards [heq, hXY_eq] with ω hω hxy
  rw [← hxy, max_self] at hω
  have hprod : (1 - (a + b)) * X ω = 0 := by linear_combination hω
  exact (mul_eq_zero.mp hprod).resolve_left (by linarith)
