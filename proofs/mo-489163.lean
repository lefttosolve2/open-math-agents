import OMAStatements.S_mo_489163
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hid hab
  have hbd : ∀ x : ℝ, ‖Real.arctan x‖ ≤ Real.pi / 2 := by
    intro x
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hM : Integrable (fun ω => Real.arctan (max (X ω) (Y ω))) μ :=
    Integrable.of_bound
      (Real.measurable_arctan.comp_aemeasurable hid.aemeasurable_fst).aestronglyMeasurable
      (Real.pi / 2) (Filter.Eventually.of_forall fun ω => hbd _)
  have hL : Integrable (fun ω => Real.arctan (a * X ω + b * Y ω)) μ :=
    Integrable.of_bound
      (Real.measurable_arctan.comp_aemeasurable hid.aemeasurable_snd).aestronglyMeasurable
      (Real.pi / 2) (Filter.Eventually.of_forall fun ω => hbd _)
  have hint : ∫ ω, Real.arctan (max (X ω) (Y ω)) ∂μ = ∫ ω, Real.arctan (a * X ω + b * Y ω) ∂μ :=
    (hid.comp Real.measurable_arctan).integral_eq
  have hle : ∀ᵐ ω ∂μ, a * X ω + b * Y ω ≤ max (X ω) (Y ω) := by
    filter_upwards [hnn] with ω hω
    have h1 : X ω ≤ max (X ω) (Y ω) := le_max_left _ _
    have h2 : Y ω ≤ max (X ω) (Y ω) := le_max_right _ _
    have h3 : 0 ≤ max (X ω) (Y ω) := hω.1.trans h1
    nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le,
      mul_nonneg (sub_nonneg.2 hab) h3]
  have hnonneg : 0 ≤ᵐ[μ] fun ω =>
      Real.arctan (max (X ω) (Y ω)) - Real.arctan (a * X ω + b * Y ω) := by
    filter_upwards [hle] with ω hω
    exact sub_nonneg.2 (Real.arctan_strictMono.monotone hω)
  have hzero : ∫ ω, (Real.arctan (max (X ω) (Y ω)) - Real.arctan (a * X ω + b * Y ω)) ∂μ = 0 := by
    rw [integral_sub hM hL, hint, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hM.sub hL)).1 hzero
  have key : ∀ᵐ ω ∂μ, X ω = Y ω ∧ (a + b < 1 → X ω = 0) := by
    filter_upwards [hae, hnn] with ω h0 hω
    have heq : max (X ω) (Y ω) = a * X ω + b * Y ω :=
      Real.arctan_injective (sub_eq_zero.1 h0)
    obtain ⟨hx, hy⟩ := hω
    have hXY : X ω = Y ω := by
      rcases le_total (X ω) (Y ω) with h | h
      · rw [max_eq_right h] at heq
        by_contra hne
        have hlt : X ω < Y ω := lt_of_le_of_ne h hne
        have hYpos : 0 < Y ω := lt_of_le_of_lt hx hlt
        nlinarith [mul_pos ha (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 hab) hYpos.le]
      · rw [max_eq_left h] at heq
        by_contra hne
        have hlt : Y ω < X ω := lt_of_le_of_ne h (Ne.symm hne)
        have hXpos : 0 < X ω := lt_of_le_of_lt hy hlt
        nlinarith [mul_pos hb (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 hab) hXpos.le]
    refine ⟨hXY, fun hlt => ?_⟩
    rw [← hXY, max_self] at heq
    have h1 : (1 - a - b) * X ω = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact h2
  refine ⟨?_, fun hlt => ?_⟩
  · filter_upwards [key] with ω hω
    exact hω.1
  · filter_upwards [key] with ω hω
    exact hω.2 hlt
