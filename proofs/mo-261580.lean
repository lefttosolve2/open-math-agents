import OMAStatements.S_mo_261580
import Mathlib

open MeasureTheory ProbabilityTheory Set OMA.S_mo_261580

private theorem mass_exp {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (expMeasure r).real (Iic x) = if 0 ≤ x then 1 - Real.exp (-(r*x)) else 0 := by
  let := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr]

private theorem half_law : (expMeasure 1).map (fun x : ℝ => x/2) = expMeasure 2 := by
  let := isProbabilityMeasure_expMeasure (show 0 < (1 : ℝ) by norm_num)
  let := isProbabilityMeasure_expMeasure (show 0 < (2 : ℝ) by norm_num)
  let : IsProbabilityMeasure ((expMeasure 1).map (fun x : ℝ => x/2)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun t : ℝ => t/2) ⁻¹' Iic x = Iic (2*x) := by
    ext t
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [hpre]
  have hv : (expMeasure 1).real (Iic (2*x)) = (expMeasure 2).real (Iic x) := by
    rw [mass_exp (by norm_num), mass_exp (by norm_num)]
    by_cases h : 0 ≤ x
    · simp [h, show 0 ≤ 2*x by positivity]
    · simp [h, show ¬ 0 ≤ 2*x by linarith]
  apply_fun ENNReal.ofReal at hv
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hv

private noncomputable def positive (x : ℝ) : ℝ := if 0 < x then x else 1

private theorem positive_gt (x : ℝ) : 0 < positive x := by
  unfold positive
  split <;> positivity

private theorem positive_meas : Measurable positive := by
  unfold positive
  exact measurable_id.ite measurableSet_Ioi measurable_const

private theorem positive_ae {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂expMeasure r, 0 < x := by
  let := isProbabilityMeasure_expMeasure hr
  have hh := mass_exp hr 0
  simp at hh
  have hzero : expMeasure r (Iic 0) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hh
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using hzero

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro h
  let ν := expMeasure 1
  let η := expMeasure 2
  let : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (by norm_num)
  let : IsProbabilityMeasure η := isProbabilityMeasure_expMeasure (by norm_num)
  let μ := ν.prod η
  let X : ℝ × ℝ → ℝ := fun z => positive z.1 + positive z.2
  let Y : ℝ × ℝ → ℝ := fun z => positive z.2
  let W : ℝ × ℝ → ℝ := fun z => positive z.1 / 2
  have hX : Measurable X := (positive_meas.comp measurable_fst).add (positive_meas.comp measurable_snd)
  have hY : Measurable Y := positive_meas.comp measurable_snd
  have hW : Measurable W := (positive_meas.comp measurable_fst).div_const _
  have hfst : μ.map Prod.fst = ν := by simp [μ]
  have hsnd : μ.map Prod.snd = η := by simp [μ]
  have hA : ∀ᵐ z : ℝ × ℝ ∂μ, 0 < z.1 := by
    have hh := positive_ae (show 0 < (1 : ℝ) by norm_num)
    change ∀ᵐ x ∂ν, 0 < x at hh
    rw [← hfst, ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi] at hh
    exact hh
  have hB : ∀ᵐ z : ℝ × ℝ ∂μ, 0 < z.2 := by
    have hh := positive_ae (show 0 < (2 : ℝ) by norm_num)
    change ∀ᵐ x ∂η, 0 < x at hh
    rw [← hsnd, ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi] at hh
    exact hh
  have hXlaw : μ.map X = hypoexp [1,2] := by
    change μ.map X = μ.map (fun z : ℝ × ℝ => z.1 + z.2)
    apply Measure.map_congr
    filter_upwards [hA,hB] with z ha hb
    simp [X, positive, ha, hb]
  have hYlaw : μ.map Y = hypoexp [2] := by
    change μ.map Y = η
    rw [← hsnd]
    apply Measure.map_congr
    filter_upwards [hB] with z hb
    simp [Y, positive, hb]
  have hWlaw : μ.map W = hypoexp [2] := by
    change μ.map W = η
    have hhalf : ν.map (fun x : ℝ => x/2) = η := half_law
    rw [← hhalf, ← hfst, Measure.map_map (by fun_prop) measurable_fst]
    apply Measure.map_congr
    filter_upwards [hA] with z ha
    simp [W, positive, ha]
  have he := h [1,2] [2] (by decide) (by decide) (by norm_num) (by norm_num)
    (ℝ × ℝ) μ X Y X W hX hY hX hW hXlaw hYlaw hXlaw hWlaw
    (fun z => by dsimp [X,Y]; linarith [positive_gt z.1])
    (fun z => by dsimp [X,W]; linarith [positive_gt z.1, positive_gt z.2])
  have ha : μ.map (fun z => X z - Y z) = ν := by
    rw [← hfst]
    apply Measure.map_congr
    filter_upwards [hA,hB] with z h₁ h₂
    simp [X,Y, positive,h₁,h₂]
  have hb : μ.map (fun z => X z - W z) = μ.map (fun z : ℝ × ℝ => z.1/2 + z.2) := by
    apply Measure.map_congr
    filter_upwards [hA,hB] with z h₁ h₂
    simp [X,W, positive,h₁,h₂]
    ring
  rw [ha, hb] at he
  let t : ℝ := 1/8
  have hpre : ((fun z : ℝ × ℝ => z.1/2 + z.2) ⁻¹' Iic t) ≤ᵐ[μ]
      Iic (2*t) ×ˢ Iic t := by
    filter_upwards [hA,hB] with z h₁ h₂ hz
    change z.1/2 + z.2 ≤ t at hz
    change z.1 ≤ 2*t ∧ z.2 ≤ t
    change 0 < z.1 at h₁
    change 0 < z.2 at h₂
    have hx : z.1 / 2 ≤ t := (le_add_of_nonneg_right h₂.le).trans hz
    have hx' := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hx
    exact ⟨by simpa [mul_comm] using hx', (le_add_of_nonneg_left (div_nonneg h₁.le (by norm_num))).trans hz⟩
  have hle : ν (Iic t) ≤ ν (Iic (2*t)) * η (Iic t) := by
    calc
      ν (Iic t) = μ ((fun z : ℝ × ℝ => z.1/2 + z.2) ⁻¹' Iic t) := by
        rw [he, Measure.map_apply (by fun_prop) measurableSet_Iic]
      _ ≤ μ (Iic (2*t) ×ˢ Iic t) := measure_mono_ae hpre
      _ = _ := Measure.prod_prod _ _
  have hle' := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_mul] at hle'
  change ν.real (Iic t) ≤ ν.real (Iic (2*t)) * η.real (Iic t) at hle'
  dsimp [ν, η] at hle'
  rw [mass_exp (by norm_num), mass_exp (by norm_num), mass_exp (by norm_num)] at hle'
  have hneg : 0 ≤ 1 - Real.exp (-(2*t)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    norm_num [t]
  have hu : 1 - Real.exp (-(2*t)) ≤ 1/4 := by
    dsimp [t]; linarith [Real.add_one_le_exp (-(2*(1/8 : ℝ)))]
  have hl : 1/9 ≤ 1 - Real.exp (-t) := by
    have hx : (9/8 : ℝ) ≤ Real.exp t := by
      dsimp [t]; linarith [Real.add_one_le_exp (1/8 : ℝ)]
    have hy : 1 / Real.exp t ≤ 1 / (9/8 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hx
    simp only [one_div, ← Real.exp_neg] at hy
    norm_num at hy
    linarith
  norm_num [show 0 ≤ t by norm_num [t], show 0 ≤ 2*t by norm_num [t]] at hle'
  nlinarith [mul_le_mul hu hu hneg (by norm_num : (0:ℝ) ≤ 1/4)]
