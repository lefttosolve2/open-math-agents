import OMAStatements.S_mo_328722

open MeasureTheory Set

private lemma integral_exp_neg_Ioo (a b : ℝ) (hab : a < b) :
    ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hab)]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).fun_neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_exp (-x)) h1
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-x) * (-1))) x :=
      h2.fun_neg
    simpa using h3
  have hint : IntervalIntegrable (fun y => Real.exp (-y)) volume a b :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
  have hexp_pos : 0 < Real.exp (-a) - Real.exp (-b) := by
    have hlt : -b < -a := neg_lt_neg hab
    linarith [Real.exp_lt_exp.mpr hlt]
  constructor
  · rintro ⟨f, hf_lp, hae⟩
    intro hlam
    -- From MemLp f p (restrict Ioo a b) with 1 ≤ p and finite measure, f is integrable on Ioo a b
    have hfin : volume (Ioo a b) < ⊤ := by simp
    haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
    have hf_int : IntegrableOn f (Ioo a b) volume := by
      have h1 := hf_lp.mono_exponent hp
      exact (memLp_one_iff_integrable).mp h1
    have hf_exp_int : IntegrableOn (fun y => Real.exp (-y) * f y) (Ioo a b) volume := by
      have hbdd : ∀ y ∈ Ioo a b, ‖Real.exp (-y)‖ ≤ Real.exp (-a) := by
        intro y hy
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith [hy.1])
      have hmeas : AEStronglyMeasurable (fun y => Real.exp (-y)) (volume.restrict (Ioo a b)) :=
        (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable
      exact hf_int.bdd_mul hmeas (ae_restrict_of_forall_mem measurableSet_Ioo hbdd)
    let C : ℝ := ∫ y in Ioo a b, Real.exp (-y) * f y
    have hfae : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x = 1 + lam * Real.exp x * C := by
      filter_upwards [hae] with x hx
      have hfactor : (∫ y in Ioo a b, Real.exp (x - y) * f y) = Real.exp x * C := by
        have hrew : (fun y => Real.exp (x - y) * f y) = (fun y => Real.exp x * (Real.exp (-y) * f y)) := by
          ext y; rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
        rw [hrew, MeasureTheory.integral_const_mul]
      rw [hfactor] at hx
      linarith
    have hprod_ae : (fun y => Real.exp (-y) * f y) =ᵐ[volume.restrict (Ioo a b)]
        (fun y => Real.exp (-y) + lam * C) := by
      filter_upwards [hfae] with y hy
      rw [hy]
      calc Real.exp (-y) * (1 + lam * Real.exp y * C)
          = Real.exp (-y) + lam * C * (Real.exp (-y) * Real.exp y) := by ring
        _ = Real.exp (-y) + lam * C * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ = Real.exp (-y) + lam * C := by ring
    have hC_eq : C = (Real.exp (-a) - Real.exp (-b)) + lam * C * (b - a) := by
      have hint1 : IntegrableOn (fun y => Real.exp (-y)) (Ioo a b) volume :=
        (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun _ : ℝ => lam * C) (Ioo a b) volume :=
        integrableOn_const (by simp)
      calc C = ∫ y in Ioo a b, (Real.exp (-y) + lam * C) := integral_congr_ae hprod_ae
        _ = (∫ y in Ioo a b, Real.exp (-y)) + (∫ _ in Ioo a b, lam * C) :=
            integral_add hint1 hint2
        _ = (Real.exp (-a) - Real.exp (-b)) + volume.real (Ioo a b) • (lam * C) := by
            rw [integral_exp_neg_Ioo a b hab, setIntegral_const]
        _ = (Real.exp (-a) - Real.exp (-b)) + lam * C * (b - a) := by
            rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (le_of_lt hba_pos),
              smul_eq_mul, mul_comm]
    rw [hlam] at hC_eq
    have hcancel : (1 / (b - a)) * C * (b - a) = C := by field_simp
    rw [hcancel] at hC_eq
    linarith
  · intro hlam
    have hden_ne : 1 - lam * (b - a) ≠ 0 := by
      intro h0
      apply hlam
      field_simp
      linarith
    let C : ℝ := (Real.exp (-a) - Real.exp (-b)) / (1 - lam * (b - a))
    let f : ℝ → ℝ := fun x => 1 + lam * C * Real.exp x
    have hf_cont : Continuous f := by fun_prop
    have hf_lp : MemLp f p (volume.restrict (Ioo a b)) := by
      haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
      have hbdd : ∃ K : ℝ, ∀ x ∈ Ioo a b, ‖f x‖ ≤ K := by
        refine ⟨1 + |lam * C| * Real.exp b, fun x hx => ?_⟩
        dsimp only [f]
        calc ‖1 + lam * C * Real.exp x‖
            ≤ ‖(1 : ℝ)‖ + ‖lam * C * Real.exp x‖ := norm_add_le _ _
          _ = 1 + |lam * C| * Real.exp x := by
              rw [norm_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ 1 + |lam * C| * Real.exp b := by
              have hle : Real.exp x ≤ Real.exp b := Real.exp_le_exp.mpr (le_of_lt hx.2)
              nlinarith [abs_nonneg (lam * C)]
      rcases hbdd with ⟨K, hK⟩
      exact MemLp.of_bound hf_cont.aestronglyMeasurable K
        (ae_restrict_of_forall_mem measurableSet_Ioo hK)
    have hC_int : ∫ y in Ioo a b, Real.exp (-y) * f y = C := by
      have hrew : (fun y => Real.exp (-y) * f y) = (fun y => Real.exp (-y) + lam * C) := by
        ext y
        dsimp only [f]
        calc Real.exp (-y) * (1 + lam * C * Real.exp y)
            = Real.exp (-y) + lam * C * (Real.exp (-y) * Real.exp y) := by ring
          _ = Real.exp (-y) + lam * C * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ = Real.exp (-y) + lam * C := by ring
      have hint1 : IntegrableOn (fun y => Real.exp (-y)) (Ioo a b) volume :=
        (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun _ : ℝ => lam * C) (Ioo a b) volume :=
        integrableOn_const (by simp)
      rw [hrew, integral_add hint1 hint2, integral_exp_neg_Ioo a b hab, setIntegral_const,
        Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (le_of_lt hba_pos), smul_eq_mul]
      have hCdef : C * (1 - lam * (b - a)) = Real.exp (-a) - Real.exp (-b) :=
        div_mul_cancel₀ _ hden_ne
      linarith
    refine ⟨f, hf_lp, Filter.Eventually.of_forall fun x => ?_⟩
    have hfactor : (∫ y in Ioo a b, Real.exp (x - y) * f y) = Real.exp x * C := by
      have hrew : (fun y => Real.exp (x - y) * f y) = (fun y => Real.exp x * (Real.exp (-y) * f y)) := by
        ext y; rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      rw [hrew, MeasureTheory.integral_const_mul, hC_int]
    rw [hfactor]
    dsimp only [f]
    ring
