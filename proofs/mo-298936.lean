import OMAStatements.S_mo_298936
open MeasureTheory OMA.S_mo_298936

private theorem local_bound {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : Integrable f) (hg : Continuous g) (hb : ∀ s ∈ Set.Icc 0 t, |g s| ≤ 1) :
    ‖∫ s in 0..t, f s * g s‖ ≤ ∫ s in 0..t, |f s| := by
  apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
  apply intervalIntegral.integral_mono_on ht ((hf.intervalIntegrable.mul_continuousOn hg.continuousOn).norm) (hf.abs.intervalIntegrable)
  intro s hs
  rw [Real.norm_eq_abs, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg (f s))

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  constructor
  · intro ε he
    refine ⟨by simp [kernel], ?_, ?_⟩
    · intro t
      have hd : HasDerivAt (fun x : ℝ => Real.exp (-ε*x)) (Real.exp (-ε*t) * (-ε)) t := by
        convert (((hasDerivAt_id t).const_mul (-ε)).exp) using 1 <;> simp
      convert (((hasDerivAt_id t).mul hd).prodMk hd) using 1
      · rfl
      · apply Prod.ext <;> dsimp [kernel] <;> ring
    · intro f hf t ht
      have hb (s : ℝ) (hs : s ∈ Set.Icc 0 t) : |Real.exp (-ε*(t-s))| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.2)
      rw [response, Prod.norm_def, max_le_iff]
      constructor
      · apply local_bound ht.1 hf (by unfold kernel; fun_prop)
        intro s hs
        change |(t-s)*Real.exp (-ε*(t-s))| ≤ 1
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        simpa using mul_le_mul (show t-s ≤ 1 by linarith [ht.2, hs.1]) (hb s hs) (abs_nonneg _) zero_le_one
      · exact local_bound ht.1 hf (by unfold kernel; fun_prop) hb
  · refine ⟨(integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp [Real.volume_Ioc])), ?_, ?_⟩
    · have hab : (fun s => |input s|) = input := by
        funext s
        by_cases hs : s ∈ Set.Ioc (0:ℝ) 1 <;> simp [input, hs]
      rw [hab, input, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, Real.volume_real_Ioc]
      norm_num
    · intro K
      let c := Real.exp (-1)
      have hc : 0 < c := Real.exp_pos _
      let t := (|K|+1)/c+2
      have hq : 0 < (|K|+1)/c := by positivity
      have ht : 1 < t := by dsimp [t]; linarith
      have ht0 : 0 < t := by linarith
      have hk : K < (t-1)*c := by
        have hh := div_mul_cancel₀ (|K|+1) hc.ne'
        dsimp only [t]
        nlinarith [le_abs_self K]
      refine ⟨1/t, t, by positivity, ht, ?_⟩
      let g : ℝ → ℝ := fun s => (t-s)*Real.exp (-(1/t)*(t-s))
      have hg : Continuous g := by dsimp [g]; fun_prop
      have hid : (fun s => input s * (kernel (1/t) (t-s)).1) = (Set.Ioc (0:ℝ) 1).indicator g := by
        funext s
        by_cases hs : s ∈ Set.Ioc (0:ℝ) 1 <;> simp [input, kernel, g, hs]
      have hi : (response (1/t) input t).1 = ∫ s in 0..1, g s := by
        change (∫ s in 0..t, input s * (kernel (1/t) (t-s)).1) = _
        rw [hid, intervalIntegral.integral_of_le ht0.le, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.le), intervalIntegral.integral_of_le zero_le_one]
      have hl : (t-1)*c ≤ ∫ s in 0..1, g s := by
        calc
          _ = ∫ _s in (0:ℝ)..1, (t-1)*c := by simp
          _ ≤ _ := by
            apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (hg.intervalIntegrable 0 1)
            intro s hs
            apply mul_le_mul (by linarith [hs.2] : t-1 ≤ t-s) _ hc.le (by linarith [hs.2])
            apply Real.exp_le_exp.mpr
            have hh := div_mul_cancel₀ (1:ℝ) ht0.ne'
            nlinarith [mul_nonneg (show 0 ≤ 1/t by positivity) hs.1]
      apply lt_of_lt_of_le (hk.trans_le hl)
      rw [← hi, Prod.norm_def]
      exact (le_abs_self _).trans (le_max_left _ _)
