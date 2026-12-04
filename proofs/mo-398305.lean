import OMAStatements.S_mo_398305

open MeasureTheory Set Real
open scoped ENNReal Interval

theorem OMA.solution : type_of% @OMA.S_mo_398305.main := by
  constructor
  · intro p q t hq ht ht1
    let s := t^((p:ℝ)/(q:ℝ))
    have hs : 0 ≤ s := rpow_nonneg ht.le _
    have hs1 : s ≤ 1 := rpow_le_one ht.le ht1 (by positivity)
    have hp : s^q = t^p := by
      dsimp [s]
      rw [← Real.rpow_mul_natCast ht.le,div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
    have he : {x : ℝ | x ∈ Icc 0 1 ∧ 0 ≤ t^p-x^q} = Icc 0 s := by
      ext x
      constructor
      · rintro ⟨hx,hxu⟩
        rw [← hp,sub_nonneg] at hxu
        exact ⟨hx.1,(pow_le_pow_iff_left₀ hx.1 hs hq.ne').mp hxu⟩
      · intro hx
        exact ⟨⟨hx.1,hx.2.trans hs1⟩,sub_nonneg.mpr
          (((pow_le_pow_iff_left₀ hx.1 hs hq.ne').mpr hx.2).trans_eq hp)⟩
    rw [he,Real.volume_Icc,sub_zero]
  · intro t ht ht1
    let S := {z : ℝ × ℝ | z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 ∧ z.1*z.2 ≤ t}
    let A := Icc (0:ℝ) t
    let B := Ioc t 1
    let f := A.indicator (fun _ : ℝ => (1:ℝ≥0∞))
    let g := B.indicator (fun x => ENNReal.ofReal (t/x))
    have hS : MeasurableSet S := (measurableSet_Icc.preimage continuous_fst.measurable).inter
      ((measurableSet_Icc.preimage continuous_snd.measurable).inter
        (isClosed_le (continuous_fst.mul continuous_snd) continuous_const).measurableSet)
    have hs (x : ℝ) : volume ((fun y : ℝ => (x,y)) ⁻¹' S) = f x+g x := by
      by_cases hx : x ∈ A
      · have hxB : x ∉ B := fun h => (not_lt_of_ge hx.2) h.1
        have hset : (fun y : ℝ => (x,y)) ⁻¹' S = Icc 0 1 := by
          ext y
          constructor
          · intro h
            exact h.2.1
          · intro h
            exact ⟨⟨hx.1,hx.2.trans ht1⟩,h,
              ((mul_le_mul_of_nonneg_left h.2 hx.1).trans_eq (mul_one _)).trans hx.2⟩
        rw [hset,Real.volume_Icc,sub_zero,ENNReal.ofReal_one]
        simp [f,g,hx,hxB]
      · by_cases hxB : x ∈ B
        · have hxp : 0 < x := ht.trans hxB.1
          have hset : (fun y : ℝ => (x,y)) ⁻¹' S = Icc 0 (t/x) := by
            ext y
            constructor
            · intro h
              exact ⟨h.2.1.1,(le_div_iff₀ hxp).mpr (by simpa only [mul_comm] using h.2.2)⟩
            · intro h
              refine ⟨⟨hxp.le,hxB.2⟩,⟨h.1,h.2.trans ?_⟩,?_⟩
              · exact (div_le_one hxp).mpr hxB.1.le
              · exact by simpa only [mul_comm] using (le_div_iff₀ hxp).mp h.2
          rw [hset,Real.volume_Icc,sub_zero]
          simp [f,g,hx,hxB]
        · have hset : (fun y : ℝ => (x,y)) ⁻¹' S = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro y hy
            rcases le_or_gt x t with h | h
            · exact hx ⟨hy.1.1,h⟩
            · exact hxB ⟨h,hy.1.2⟩
          simp [hset,f,g,hx,hxB]
    change volume S = _
    rw [Measure.volume_eq_prod,Measure.prod_apply hS]
    simp_rw [hs]
    have hf : Measurable f := measurable_const.indicator measurableSet_Icc
    rw [lintegral_add_left hf]
    dsimp only [f,g]
    rw [lintegral_indicator measurableSet_Icc,lintegral_indicator measurableSet_Ioc,lintegral_const,one_mul,
      Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    have hcont : ContinuousOn (fun x : ℝ => t/x) (Icc t 1) :=
      continuousOn_const.div continuous_id.continuousOn (fun x hx => (ht.trans_le hx.1).ne')
    have hi : IntervalIntegrable (fun x : ℝ => t/x) volume t 1 :=
      (by simpa only [uIcc_of_le ht1] using hcont : ContinuousOn _ (uIcc t 1)).intervalIntegrable
    have hn : ∀ᵐ x ∂(volume.restrict B), 0 ≤ t/x :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun _ hx => div_nonneg ht.le (ht.trans hx.1).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,← intervalIntegral.integral_of_le ht1]
    rw [show (fun x : ℝ => t/x) = (fun x => t*x⁻¹) from funext (fun x => div_eq_mul_inv t x),
      intervalIntegral.integral_const_mul,integral_inv_of_pos ht zero_lt_one]
    exact (ENNReal.ofReal_add ht.le (mul_nonneg ht.le (Real.log_nonneg (by
      simpa only [one_div] using (le_div_iff₀ ht).mpr (by simpa using ht1 : (1:ℝ)*t≤1))))).symm
