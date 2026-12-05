import OMAStatements.S_mo_428237
import Mathlib

namespace OMA.P428237

open Set MeasureTheory OMA.S_mo_428237
open scoped ContDiff

/-- The drift is `-σ² tanh (x - d)`, written with `sinh / cosh`. -/
lemma drift_eq (σ d : ℝ) :
    alternativeDrift σ d = fun x => -σ ^ 2 * (Real.sinh (x - d) / Real.cosh (x - d)) := by
  funext x
  have h1 : deriv (positiveSeed d) x = Real.exp (x - d) - Real.exp (-(x - d)) := by
    have ha : HasDerivAt (fun x : ℝ => x - d) 1 x := (hasDerivAt_id' x).sub_const d
    have hb : HasDerivAt (fun x : ℝ => -(x - d)) (-1) x := ha.neg
    have h' : HasDerivAt (fun x : ℝ => Real.exp (x - d) + Real.exp (-(x - d)))
        (Real.exp (x - d) - Real.exp (-(x - d))) x :=
      (ha.exp.add hb.exp).congr_deriv (by ring)
    exact h'.deriv
  unfold alternativeDrift logarithmicDrift
  rw [h1, Real.sinh_eq, Real.cosh_eq]
  unfold positiveSeed
  have hpos : Real.exp (x - d) + Real.exp (-(x - d)) ≠ 0 := by positivity
  field_simp

lemma drift_hasDerivAt (σ d x : ℝ) : HasDerivAt (alternativeDrift σ d)
    (-σ ^ 2 * ((Real.cosh (x - d) * Real.cosh (x - d) - Real.sinh (x - d) * Real.sinh (x - d))
      / Real.cosh (x - d) ^ 2)) x := by
  rw [drift_eq]
  have ha : HasDerivAt (fun x : ℝ => x - d) 1 x := (hasDerivAt_id' x).sub_const d
  have hq := (ha.sinh.div ha.cosh (Real.cosh_pos _).ne').const_mul (-σ ^ 2)
  exact hq.congr_deriv (by ring)

lemma drift_contDiff (σ d : ℝ) : ContDiff ℝ ∞ (alternativeDrift σ d) := by
  rw [drift_eq]
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => x - d) := contDiff_id.sub contDiff_const
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.sinh (x - d)) := Real.contDiff_sinh.comp h1
  have hc : ContDiff ℝ ∞ (fun x : ℝ => Real.cosh (x - d)) := Real.contDiff_cosh.comp h1
  exact contDiff_const.mul (hs.div hc (fun x => (Real.cosh_pos _).ne'))

lemma drift_injective (σ : ℝ) (hσ : σ ≠ 0) : Function.Injective (alternativeDrift σ) := by
  intro d e h
  have h1 := congrFun h d
  simp only [drift_eq, sub_self, Real.sinh_zero, zero_div, mul_zero] at h1
  have hpos : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hc : Real.cosh (d - e) ≠ 0 := (Real.cosh_pos _).ne'
  have h2 : Real.sinh (d - e) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · exact absurd (neg_eq_zero.mp h3) hpos
    · rcases div_eq_zero_iff.mp h3 with h4 | h4
      · exact h4
      · exact absurd h4 hc
  have := Real.sinh_eq_zero.mp h2
  linarith

lemma drift_not_const (σ : ℝ) (hσ : σ ≠ 0) (d : ℝ) :
    ¬ ∃ c : ℝ, alternativeDrift σ d = fun _ => c := by
  rintro ⟨c, hc⟩
  have h0 := congrFun hc d
  have h1 := congrFun hc (d + 1)
  simp only [drift_eq, sub_self, Real.sinh_zero, zero_div, mul_zero, add_sub_cancel_left]
    at h0 h1
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hc' : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hσ2 : 0 < σ ^ 2 := by positivity
  have : 0 < σ ^ 2 * (Real.sinh 1 / Real.cosh 1) := by positivity
  linarith

/-- The action is an endpoint constant plus the Dirichlet energy over `σ²`. -/
lemma action_eq (σ : ℝ) (hσ : σ ≠ 0) (d a b : ℝ) (z : ℝ → ℝ) (hz : ContDiff ℝ 1 z) :
    action σ a b (alternativeDrift σ d) z =
      σ ^ 2 * (b - a)
        + 2 * (Real.log (Real.cosh (z b - d)) - Real.log (Real.cosh (z a - d)))
        + (∫ t in a..b, deriv z t ^ 2) / σ ^ 2 := by
  have hzc : Continuous z := hz.continuous
  have hdc : Continuous (deriv z) := hz.continuous_deriv le_rfl
  have hzd : ∀ t, HasDerivAt z (deriv z t) t := fun t => (hz.differentiable_one t).hasDerivAt
  have hpt : ∀ t, ((alternativeDrift σ d (z t) - deriv z t) ^ 2 / σ ^ 2
        - deriv (alternativeDrift σ d) (z t))
      = (σ ^ 2 + 2 * (Real.sinh (z t - d) * deriv z t / Real.cosh (z t - d)))
        + deriv z t ^ 2 / σ ^ 2 := by
    intro t
    rw [(drift_hasDerivAt σ d (z t)).deriv]
    simp only [drift_eq]
    have hc : Real.cosh (z t - d) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp
    ring
  have hF : ∀ t, HasDerivAt (fun t => σ ^ 2 * t + 2 * Real.log (Real.cosh (z t - d)))
      (σ ^ 2 + 2 * (Real.sinh (z t - d) * deriv z t / Real.cosh (z t - d))) t := by
    intro t
    have h1 : HasDerivAt (fun t => z t - d) (deriv z t) t := (hzd t).sub_const d
    have h2 := (h1.cosh.log (Real.cosh_pos _).ne').const_mul 2
    have h3 : HasDerivAt (fun t : ℝ => σ ^ 2 * t) (σ ^ 2) t := by
      simpa using (hasDerivAt_id' t).const_mul (σ ^ 2)
    exact h3.add h2
  have hy : Continuous (fun t => z t - d) := hzc.sub continuous_const
  have hcont1 : Continuous
      (fun t => σ ^ 2 + 2 * (Real.sinh (z t - d) * deriv z t / Real.cosh (z t - d))) :=
    continuous_const.add (continuous_const.mul
      (((Real.continuous_sinh.comp hy).mul hdc).div (Real.continuous_cosh.comp hy)
        (fun t => (Real.cosh_pos _).ne')))
  have hcont2 : Continuous (fun t => deriv z t ^ 2 / σ ^ 2) := (hdc.pow 2).div_const _
  have hftc : ∫ t in a..b,
        (σ ^ 2 + 2 * (Real.sinh (z t - d) * deriv z t / Real.cosh (z t - d)))
      = (σ ^ 2 * b + 2 * Real.log (Real.cosh (z b - d)))
        - (σ ^ 2 * a + 2 * Real.log (Real.cosh (z a - d))) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => σ ^ 2 * t + 2 * Real.log (Real.cosh (z t - d)))
      (fun t _ => hF t) (hcont1.intervalIntegrable a b)
  unfold action
  rw [intervalIntegral.integral_congr (fun t _ => hpt t),
    intervalIntegral.integral_add (hcont1.intervalIntegrable a b)
      (hcont2.intervalIntegrable a b),
    intervalIntegral.integral_div, hftc]
  ring

/-- Minimality for the drift is minimality of the Dirichlet energy. -/
lemma isGlobalMinimizer_iff (σ : ℝ) (hσ : σ ≠ 0) (d a b x₀ x₁ : ℝ) (z : ℝ → ℝ) :
    IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z ↔
      (ContDiff ℝ 1 z ∧ z a = x₀ ∧ z b = x₁ ∧
        ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → w a = x₀ → w b = x₁ →
          (∫ t in a..b, deriv z t ^ 2) ≤ ∫ t in a..b, deriv w t ^ 2) := by
  have hpos : 0 < σ ^ 2 := by positivity
  unfold IsGlobalMinimizer
  constructor
  · rintro ⟨hz, ha, hb, h⟩
    refine ⟨hz, ha, hb, fun w hw hwa hwb => ?_⟩
    have h1 := h w hw hwa hwb
    rw [action_eq σ hσ d a b z hz, action_eq σ hσ d a b w hw, ha, hb, hwa, hwb] at h1
    have h2 : (∫ t in a..b, deriv z t ^ 2) / σ ^ 2 ≤ (∫ t in a..b, deriv w t ^ 2) / σ ^ 2 := by
      linarith
    exact (div_le_div_iff_of_pos_right hpos).mp h2
  · rintro ⟨hz, ha, hb, h⟩
    refine ⟨hz, ha, hb, fun w hw hwa hwb => ?_⟩
    rw [action_eq σ hσ d a b z hz, action_eq σ hσ d a b w hw, ha, hb, hwa, hwb]
    have h2 := (div_le_div_iff_of_pos_right hpos).mpr (h w hw hwa hwb)
    linarith

/-- Completing the square in the Dirichlet energy. -/
lemma energy_split (a b m : ℝ) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) :
    ∫ t in a..b, deriv w t ^ 2 =
      (2 * m * (w b - w a) - m ^ 2 * (b - a)) + ∫ t in a..b, (deriv w t - m) ^ 2 := by
  have hdc : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hpt : ∀ t, deriv w t ^ 2 = (2 * m * deriv w t - m ^ 2) + (deriv w t - m) ^ 2 := by
    intro t; ring
  have hc1 : Continuous (fun t => 2 * m * deriv w t - m ^ 2) :=
    (continuous_const.mul hdc).sub continuous_const
  have hc2 : Continuous (fun t => (deriv w t - m) ^ 2) := (hdc.sub continuous_const).pow 2
  have hF : ∀ t, HasDerivAt (fun t => 2 * m * w t - m ^ 2 * t)
      (2 * m * deriv w t - m ^ 2) t := by
    intro t
    have h1 := ((hw.differentiable_one t).hasDerivAt).const_mul (2 * m)
    have h3 : HasDerivAt (fun t : ℝ => m ^ 2 * t) (m ^ 2) t := by
      simpa using (hasDerivAt_id' t).const_mul (m ^ 2)
    exact h1.sub h3
  have hftc : ∫ t in a..b, (2 * m * deriv w t - m ^ 2)
      = (2 * m * w b - m ^ 2 * b) - (2 * m * w a - m ^ 2 * a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 2 * m * w t - m ^ 2 * t)
      (fun t _ => hF t) (hc1.intervalIntegrable a b)
  rw [intervalIntegral.integral_congr (fun t _ => hpt t),
    intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
    hftc]
  ring

lemma energy_eq (a b x₀ x₁ : ℝ) (hab : a < b) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w)
    (ha : w a = x₀) (hb : w b = x₁) :
    ∫ t in a..b, deriv w t ^ 2 =
      (b - a) * ((x₁ - x₀) / (b - a)) ^ 2
        + ∫ t in a..b, (deriv w t - (x₁ - x₀) / (b - a)) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [energy_split a b ((x₁ - x₀) / (b - a)) w hw, ha, hb]
  congr 1
  field_simp
  ring

lemma line_hasDerivAt (a b x₀ x₁ t : ℝ) :
    HasDerivAt (line a b x₀ x₁) ((x₁ - x₀) / (b - a)) t := by
  have h' : HasDerivAt (fun t => x₀ + (t - a) * ((x₁ - x₀) / (b - a)))
      ((x₁ - x₀) / (b - a)) t :=
    ((((hasDerivAt_id' t).sub_const a).mul_const ((x₁ - x₀) / (b - a))).const_add
      x₀).congr_deriv (by ring)
  exact h'

lemma line_contDiff (a b x₀ x₁ : ℝ) : ContDiff ℝ 1 (line a b x₀ x₁) := by
  have h : ContDiff ℝ 1 (fun t : ℝ => x₀ + (t - a) * ((x₁ - x₀) / (b - a))) := by fun_prop
  exact h

lemma line_deriv (a b x₀ x₁ : ℝ) :
    deriv (line a b x₀ x₁) = fun _ => (x₁ - x₀) / (b - a) := by
  funext t
  exact (line_hasDerivAt a b x₀ x₁ t).deriv

lemma line_left (a b x₀ x₁ : ℝ) : line a b x₀ x₁ a = x₀ := by
  simp [line]

lemma line_right (a b x₀ x₁ : ℝ) (hab : a < b) : line a b x₀ x₁ b = x₁ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  unfold line
  field_simp
  ring

lemma line_energy (a b x₀ x₁ : ℝ) :
    ∫ t in a..b, deriv (line a b x₀ x₁) t ^ 2 = (b - a) * ((x₁ - x₀) / (b - a)) ^ 2 := by
  simp only [line_deriv]
  rw [intervalIntegral.integral_const, smul_eq_mul]

lemma line_isMin (σ : ℝ) (hσ : σ ≠ 0) (d a b x₀ x₁ : ℝ) (hab : a < b) :
    IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) (line a b x₀ x₁) := by
  rw [isGlobalMinimizer_iff σ hσ]
  refine ⟨line_contDiff a b x₀ x₁, line_left a b x₀ x₁, line_right a b x₀ x₁ hab, ?_⟩
  intro w hw hwa hwb
  rw [energy_eq a b x₀ x₁ hab w hw hwa hwb, line_energy]
  have h := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (fun t _ => sq_nonneg (deriv w t - (x₁ - x₀) / (b - a)))
  linarith

lemma line_unique (σ : ℝ) (hσ : σ ≠ 0) (d a b x₀ x₁ : ℝ) (hab : a < b) (z : ℝ → ℝ)
    (hz : IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z) :
    EqOn z (line a b x₀ x₁) (Icc a b) := by
  rw [isGlobalMinimizer_iff σ hσ] at hz
  obtain ⟨hzc, hza, hzb, hmin⟩ := hz
  have h1 := hmin (line a b x₀ x₁) (line_contDiff a b x₀ x₁) (line_left a b x₀ x₁)
    (line_right a b x₀ x₁ hab)
  rw [energy_eq a b x₀ x₁ hab z hzc hza hzb, line_energy] at h1
  have hdc : Continuous (deriv z) := hzc.continuous_deriv le_rfl
  have hc2 : Continuous (fun t => (deriv z t - (x₁ - x₀) / (b - a)) ^ 2) :=
    (hdc.sub continuous_const).pow 2
  have hle : ∫ t in a..b, (deriv z t - (x₁ - x₀) / (b - a)) ^ 2 ≤ 0 := by linarith
  have hzero : ∀ c ∈ Icc a b, deriv z c = (x₁ - x₀) / (b - a) := by
    intro c hc
    by_contra hne
    have hpos : 0 < (deriv z c - (x₁ - x₀) / (b - a)) ^ 2 := by
      have : deriv z c - (x₁ - x₀) / (b - a) ≠ 0 := sub_ne_zero.mpr hne
      positivity
    have h2 := intervalIntegral.integral_pos hab hc2.continuousOn
      (fun t _ => sq_nonneg (deriv z t - (x₁ - x₀) / (b - a))) ⟨c, hc, hpos⟩
    linarith
  intro t ht
  have hft : ∫ s in a..t, deriv z s = z t - z a :=
    intervalIntegral.integral_deriv_eq_sub (fun s _ => hzc.differentiable_one s)
      (hdc.intervalIntegrable a t)
  have hcongr : ∫ s in a..t, deriv z s = ∫ _s in a..t, (x₁ - x₀) / (b - a) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hzero s ⟨hs.1, hs.2.trans ht.2⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, hza] at hft
  unfold line
  linarith

end OMA.P428237

theorem OMA.solution : type_of% @OMA.S_mo_428237.main := by
  intro σ hσ
  refine ⟨OMA.P428237.drift_injective σ hσ,
    fun d => ⟨OMA.P428237.drift_contDiff σ d, OMA.P428237.drift_not_const σ hσ d⟩, ?_, ?_⟩
  · intro d e a b x₀ x₁ z
    rw [OMA.P428237.isGlobalMinimizer_iff σ hσ d, OMA.P428237.isGlobalMinimizer_iff σ hσ e]
  · intro d a b x₀ x₁ hab
    exact ⟨OMA.P428237.line_isMin σ hσ d a b x₀ x₁ hab,
      fun z hz => OMA.P428237.line_unique σ hσ d a b x₀ x₁ hab z hz⟩
