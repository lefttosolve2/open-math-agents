import OMAStatements.S_mo_176720
import Mathlib


open Set MeasureTheory in
lemma Yosc (f : (Fin 1 → ℝ) → ℝ) (hf : Continuous f) (a : Fin 1 → ℝ) (l c : ℝ) (hl : 0 < l)
    (hc : ∀ x ∈ OMA.S_mo_176720.cube a l, ∀ y ∈ OMA.S_mo_176720.cube a l, |f x - f y| ≤ c) :
    0 ≤ OMA.S_mo_176720.oscillation a l f ∧ OMA.S_mo_176720.oscillation a l f ≤ c := by
  have hV : (volume (OMA.S_mo_176720.cube a l)).toReal = l := by
    simp [OMA.S_mo_176720.cube, Real.volume_Icc_pi, hl.le]
  have hV' : volume.real (OMA.S_mo_176720.cube a l) = l := hV
  have hfin : volume (OMA.S_mo_176720.cube a l) < ⊤ := isCompact_Icc.measure_lt_top
  have hint : IntegrableOn f (OMA.S_mo_176720.cube a l) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  haveI : IsFiniteMeasure (volume.restrict (OMA.S_mo_176720.cube a l)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hM : ∀ x ∈ OMA.S_mo_176720.cube a l, |f x - OMA.S_mo_176720.cubeMean a l f| ≤ c := by
    intro x hx
    have e : f x - OMA.S_mo_176720.cubeMean a l f =
        (∫ y in OMA.S_mo_176720.cube a l, (f x - f y)) / l := by
      rw [integral_sub (integrable_const _) hint, setIntegral_const, smul_eq_mul, hV',
        OMA.S_mo_176720.cubeMean, hV]
      field_simp
    rw [e, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    have := norm_setIntegral_le_of_norm_le_const (f := fun y => f x - f y) hfin
      (fun y hy => by rw [Real.norm_eq_abs]; exact hc x hx y hy)
    rw [hV'] at this
    exact this
  have hint2 : IntegrableOn (fun x => |f x - OMA.S_mo_176720.cubeMean a l f|)
      (OMA.S_mo_176720.cube a l) :=
    (by fun_prop : Continuous (fun x => |f x - OMA.S_mo_176720.cubeMean a l f|)).continuousOn.integrableOn_compact isCompact_Icc
  unfold OMA.S_mo_176720.oscillation
  rw [OMA.S_mo_176720.cubeMean, hV]
  constructor
  · exact div_nonneg (setIntegral_nonneg measurableSet_Icc (fun x _ => abs_nonneg _)) hl.le
  · rw [div_le_iff₀ hl]
    have := norm_setIntegral_le_of_norm_le_const hfin
      (fun y hy => (by rw [Real.norm_eq_abs, abs_abs]; exact hM y hy :
        ‖|f y - OMA.S_mo_176720.cubeMean a l f|‖ ≤ c))
    rw [hV', Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this

open Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176720.main) := by
  intro H
  set f : (Fin 1 → ℝ) → ℝ := fun x => Real.sin (2 * Real.pi * x 0) with hfdef
  have hfc : Continuous f := by fun_prop
  have hper : ∀ i : Fin 1, Function.Periodic f (Pi.single i 1) := by
    intro i x
    rw [Subsingleton.elim i 0]
    simp only [hfdef, Pi.add_apply, Pi.single_eq_same]
    rw [show 2 * Real.pi * (x 0 + 1) = 2 * Real.pi * x 0 + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hlip : ∀ (a : Fin 1 → ℝ) (l : ℝ), 0 < l → ∀ x ∈ OMA.S_mo_176720.cube a l,
      ∀ y ∈ OMA.S_mo_176720.cube a l, |f x - f y| ≤ 2 * Real.pi * l := by
    intro a l hl x hx y hy
    have h1 := hx.1 0; have h2 := hx.2 0; have h3 := hy.1 0; have h4 := hy.2 0
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    gcongr
    rw [abs_le]; constructor <;> linarith
  have hbd : ∀ (a : Fin 1 → ℝ) (l : ℝ), 0 < l → ∀ x ∈ OMA.S_mo_176720.cube a l,
      ∀ y ∈ OMA.S_mo_176720.cube a l, |f x - f y| ≤ 2 := by
    intro a l hl x hx y hy
    have := Real.abs_sin_le_one (2 * Real.pi * x 0)
    have := Real.abs_sin_le_one (2 * Real.pi * y 0)
    exact (abs_sub _ _).trans (by simp only [hfdef]; linarith)
  have htop : OMA.S_mo_176720.bmo f ⊤ ≤ ENNReal.ofReal 2 := by
    unfold OMA.S_mo_176720.bmo
    refine iSup_le fun a => iSup_le fun l => iSup_le fun hl => iSup_le fun _ => ?_
    exact ENNReal.ofReal_le_ofReal (Yosc f hfc a l 2 hl (hbd a l hl)).2
  -- positivity of the oscillation on the unit cube
  have hpos : 0 < OMA.S_mo_176720.oscillation (0 : Fin 1 → ℝ) 1 f := by
    have hV : (volume (OMA.S_mo_176720.cube (0 : Fin 1 → ℝ) 1)).toReal = 1 := by
      simp [OMA.S_mo_176720.cube, Real.volume_Icc_pi]
    unfold OMA.S_mo_176720.oscillation
    rw [OMA.S_mo_176720.cubeMean, hV, div_one]
    set M := OMA.S_mo_176720.cubeMean (0 : Fin 1 → ℝ) 1 f
    unfold OMA.S_mo_176720.cube
    have hcont : Continuous (fun x => |f x - M|) := by fun_prop
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => abs_nonneg _))
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)]
    have hU : IsOpen {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < 1 ∧ f x ≠ M} := by
      refine (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt (continuous_apply 0) continuous_const).inter (isOpen_ne_fun hfc continuous_const))
    have hne : ({x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < 1 ∧ f x ≠ M}).Nonempty := by
      by_cases hM : M = 1
      · refine ⟨fun _ => 3/4, by norm_num, by norm_num, ?_⟩
        simp only [hfdef, hM]
        rw [show 2 * Real.pi * (3/4) = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
          Real.cos_pi]
        norm_num
      · refine ⟨fun _ => 1/4, by norm_num, by norm_num, ?_⟩
        simp only [hfdef]
        rw [show 2 * Real.pi * (1/4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
        exact fun h => hM h.symm
    refine lt_of_lt_of_le (hU.measure_pos volume hne) (measure_mono ?_)
    rintro x ⟨h0, h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [Function.mem_support]
      exact abs_ne_zero.mpr (sub_ne_zero.mpr h2)
    · refine ⟨fun i => ?_, fun i => ?_⟩ <;> rw [Subsingleton.elim i 0]
      · simpa using h0.le
      · simpa using h1.le
  set o := OMA.S_mo_176720.oscillation (0 : Fin 1 → ℝ) 1 f
  have hr : 0 < o / (4 * Real.pi) := by positivity
  have hEq := H 1 one_pos f hper hfc.locallyIntegrable
    (lt_of_le_of_lt htop ENNReal.ofReal_lt_top) (o / (4 * Real.pi)) hr
  have hsmall : OMA.S_mo_176720.bmo f (ENNReal.ofReal (o / (4 * Real.pi))) ≤ ENNReal.ofReal (o / 2) := by
    unfold OMA.S_mo_176720.bmo
    refine iSup_le fun a => iSup_le fun l => iSup_le fun hl => iSup_le fun hlr => ?_
    rw [ENNReal.ofReal_le_ofReal_iff hr.le] at hlr
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hlr
    refine ENNReal.ofReal_le_ofReal ((Yosc f hfc a l _ hl (hlip a l hl)).2.trans ?_)
    have : 2 * Real.pi * l ≤ 2 * Real.pi * (o / (4 * Real.pi)) := by gcongr
    calc 2 * Real.pi * l ≤ 2 * Real.pi * (o / (4 * Real.pi)) := this
      _ = o / 2 := by field_simp; ring
  have hbig : ENNReal.ofReal o ≤ OMA.S_mo_176720.bmo f ⊤ := by
    unfold OMA.S_mo_176720.bmo
    exact le_iSup_of_le (0 : Fin 1 → ℝ) (le_iSup_of_le (1:ℝ) (le_iSup_of_le one_pos
      (le_iSup_of_le le_top le_rfl)))
  rw [hEq] at hsmall
  have := hbig.trans hsmall
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith
