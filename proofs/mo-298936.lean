import OMAStatements.S_mo_298936
import Mathlib

open MeasureTheory in
lemma OMA.S_mo_298936.aux_int_input (t : ℝ) (ht : 1 ≤ t) :
    ∫ s in (0:ℝ)..t, OMA.S_mo_298936.input s = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith), OMA.S_mo_298936.input,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right ht)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  have hinp : MeasureTheory.Integrable OMA.S_mo_298936.input := by
    unfold OMA.S_mo_298936.input
    exact (MeasureTheory.integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  refine ⟨?_, hinp, ?_, ?_⟩
  · intro ε hε
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_298936.kernel]
    · intro t
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-ε * t)) (Real.exp (-ε * t) * (-ε)) t := by
        have := ((hasDerivAt_id t).const_mul (-ε)).exp
        simpa using this
      have h1 : HasDerivAt (fun t : ℝ => t * Real.exp (-ε * t))
          (1 * Real.exp (-ε * t) + t * (Real.exp (-ε * t) * (-ε))) t :=
        (hasDerivAt_id t).mul h2
      have := h1.prodMk h2
      unfold OMA.S_mo_298936.kernel
      convert this using 2 <;> simp <;> ring
    · intro f hf t ht
      obtain ⟨ht0, ht1⟩ := ht
      have hfi : IntervalIntegrable (fun s => |f s|) MeasureTheory.volume 0 t :=
        hf.abs.intervalIntegrable
      rw [OMA.S_mo_298936.response, Prod.norm_def]
      apply max_le
      · apply intervalIntegral.norm_integral_le_of_norm_le ht0 _ hfi
        refine Filter.Eventually.of_forall fun s hs => ?_
        obtain ⟨hs0, hs1⟩ := hs
        simp only [OMA.S_mo_298936.kernel, norm_mul, Real.norm_eq_abs]
        have he : Real.exp (-ε * (t - s)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith
        have hp : 0 < Real.exp (-ε * (t - s)) := Real.exp_pos _
        rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s), abs_of_pos hp]
        have : (t - s) * Real.exp (-ε * (t - s)) ≤ 1 := by
          calc (t - s) * Real.exp (-ε * (t - s)) ≤ 1 * 1 := by
                apply mul_le_mul <;> linarith
            _ = 1 := by norm_num
        calc |f s| * ((t - s) * Real.exp (-ε * (t - s))) ≤ |f s| * 1 :=
              mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |f s| := mul_one _
      · apply intervalIntegral.norm_integral_le_of_norm_le ht0 _ hfi
        refine Filter.Eventually.of_forall fun s hs => ?_
        obtain ⟨hs0, hs1⟩ := hs
        simp only [OMA.S_mo_298936.kernel, norm_mul, Real.norm_eq_abs]
        have he : Real.exp (-ε * (t - s)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith
        have hp : 0 < Real.exp (-ε * (t - s)) := Real.exp_pos _
        rw [abs_of_pos hp]
        calc |f s| * Real.exp (-ε * (t - s)) ≤ |f s| * 1 :=
              mul_le_mul_of_nonneg_left he (abs_nonneg _)
          _ = |f s| := mul_one _
  · have : (fun s => |OMA.S_mo_298936.input s|) = OMA.S_mo_298936.input := by
      funext s
      unfold OMA.S_mo_298936.input
      by_cases h : s ∈ Set.Ioc (0:ℝ) 1 <;> simp [h]
    rw [this, OMA.S_mo_298936.input, MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    simp
  · intro K
    set t : ℝ := 3 * |K| + 2 with ht
    have ht1 : 1 < t := by have := abs_nonneg K; linarith
    have htpos : 0 < t := by linarith
    refine ⟨1 / t, t, by positivity, ht1, ?_⟩
    have hexp : (1:ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      apply inv_strictAnti₀ (Real.exp_pos 1)
      have := Real.exp_one_lt_d9
      linarith
    set c : ℝ := (t - 1) * Real.exp (-1) with hc
    have hcK : K < c := by
      have h1 : (t - 1) * (1 / 3) ≤ (t - 1) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left hexp.le (by linarith)
      have : (t - 1) * (1 / 3) = |K| + 1 / 3 := by rw [ht]; ring
      have := le_abs_self K
      linarith
    have hcont : Continuous fun s : ℝ => (OMA.S_mo_298936.kernel (1 / t) (t - s)).1 := by
      unfold OMA.S_mo_298936.kernel; fun_prop
    have hmono : ∫ s in (0:ℝ)..t, c * OMA.S_mo_298936.input s ≤
        ∫ s in (0:ℝ)..t, OMA.S_mo_298936.input s *
          (OMA.S_mo_298936.kernel (1 / t) (t - s)).1 := by
      apply intervalIntegral.integral_mono_on htpos.le
      · exact (hinp.intervalIntegrable).const_mul c
      · exact (hinp.intervalIntegrable).mul_continuousOn hcont.continuousOn
      · intro s hs
        unfold OMA.S_mo_298936.input
        by_cases h : s ∈ Set.Ioc (0:ℝ) 1
        · simp only [Set.indicator_of_mem h, mul_one, one_mul, OMA.S_mo_298936.kernel, hc]
          obtain ⟨h0, h1⟩ := h
          apply mul_le_mul (by linarith)
          · apply Real.exp_le_exp.mpr
            have : (1 / t) * (t - s) ≤ 1 := by
              rw [div_mul_eq_mul_div, one_mul, div_le_one htpos]; linarith
            linarith
          · exact (Real.exp_pos _).le
          · linarith
        · simp [Set.indicator_of_notMem h]
    rw [intervalIntegral.integral_const_mul, OMA.S_mo_298936.aux_int_input t ht1.le,
      mul_one] at hmono
    calc K < c := hcK
      _ ≤ (OMA.S_mo_298936.response (1 / t) OMA.S_mo_298936.input t).1 := hmono
      _ ≤ ‖(OMA.S_mo_298936.response (1 / t) OMA.S_mo_298936.input t).1‖ := le_abs_self _
      _ ≤ ‖OMA.S_mo_298936.response (1 / t) OMA.S_mo_298936.input t‖ := norm_fst_le _
