import OMAStatements.S_mo_489163
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hid hab
  have hle : ∀ᵐ ω ∂μ, a * X ω + b * Y ω ≤ max (X ω) (Y ω) := by
    filter_upwards [hnn] with ω hω
    obtain ⟨hx, hy⟩ := hω
    have h1 : X ω ≤ max (X ω) (Y ω) := le_max_left _ _
    have h2 : Y ω ≤ max (X ω) (Y ω) := le_max_right _ _
    have h3 : 0 ≤ max (X ω) (Y ω) := le_trans hx h1
    nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le,
      mul_le_mul_of_nonneg_right hab h3]
  have hid2 : IdentDistrib (fun ω => Real.arctan (max (X ω) (Y ω)))
      (fun ω => Real.arctan (a * X ω + b * Y ω)) μ μ :=
    hid.comp Real.measurable_arctan
  have hbd : ∀ x : ℝ, ‖Real.arctan x‖ ≤ Real.pi / 2 := by
    intro x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hU : Integrable (fun ω => Real.arctan (max (X ω) (Y ω))) μ :=
    Integrable.of_bound hid2.aemeasurable_fst.aestronglyMeasurable (Real.pi / 2)
      (Filter.Eventually.of_forall fun ω => hbd _)
  have hV : Integrable (fun ω => Real.arctan (a * X ω + b * Y ω)) μ :=
    Integrable.of_bound hid2.aemeasurable_snd.aestronglyMeasurable (Real.pi / 2)
      (Filter.Eventually.of_forall fun ω => hbd _)
  have hint : ∫ ω, (Real.arctan (max (X ω) (Y ω)) - Real.arctan (a * X ω + b * Y ω)) ∂μ = 0 := by
    rw [integral_sub hU hV, hid2.integral_eq, sub_self]
  have hnonneg : 0 ≤ᵐ[μ] fun ω =>
      Real.arctan (max (X ω) (Y ω)) - Real.arctan (a * X ω + b * Y ω) := by
    filter_upwards [hle] with ω hω
    exact sub_nonneg.mpr (Real.arctan_strictMono.monotone hω)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hU.sub hV)).mp hint
  have hUV : ∀ᵐ ω ∂μ, max (X ω) (Y ω) = a * X ω + b * Y ω := by
    filter_upwards [hzero] with ω hω
    exact Real.arctan_injective (sub_eq_zero.mp hω)
  have hXY : ∀ᵐ ω ∂μ, X ω = Y ω := by
    filter_upwards [hnn, hUV] with ω hω h
    obtain ⟨hx, hy⟩ := hω
    rcases le_total (X ω) (Y ω) with hxy | hxy
    · rw [max_eq_right hxy] at h
      by_contra hne
      have hlt : X ω < Y ω := lt_of_le_of_ne hxy hne
      nlinarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_right hab hy]
    · rw [max_eq_left hxy] at h
      by_contra hne
      have hlt : Y ω < X ω := lt_of_le_of_ne hxy (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_left hlt hb, mul_le_mul_of_nonneg_right hab hx]
  refine ⟨hXY, fun hlt => ?_⟩
  filter_upwards [hUV, hXY] with ω h hxy
  rw [← hxy, max_self] at h
  have h0 : (1 - (a + b)) * X ω = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h1
  · linarith
  · simpa using h1
