import OMAStatements.S_mo_298936

open MeasureTheory Set OMA.S_mo_298936

private theorem kernelDerivative (ε t : ℝ) :
    HasDerivAt (kernel ε)
      (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t := by
  have hlin : HasDerivAt (fun s : ℝ => -ε * s) (-ε) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-ε))
  have he : HasDerivAt (fun s : ℝ => Real.exp (-ε * s))
      (-ε * Real.exp (-ε * t)) t := by
    convert hlin.exp using 1 <;> ring
  have hm : HasDerivAt (fun s : ℝ => s * Real.exp (-ε * s))
      (Real.exp (-ε * t) + t * (-ε * Real.exp (-ε * t))) t := by
    with_unfolding_all
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).fun_mul he)
  have hv : (Real.exp (-ε * t) + t * (-ε * Real.exp (-ε * t)), -ε * Real.exp (-ε * t))
      = (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) := by
    simp only [kernel, Prod.mk.injEq, and_true]
    ring
  rw [← hv]
  exact hm.prodMk he

private theorem shortBound (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : Integrable f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖response ε f t‖ ≤ ∫ s in 0..t, |f s| := by
  have hExp (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) : Real.exp (-ε * (t-s)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
      (sub_nonneg.mpr hs.2))
  have hFirst (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      (t-s) * Real.exp (-ε * (t-s)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hExp s hs) (sub_nonneg.mpr hs.2)).trans
      (by rw [mul_one]; linarith [ht.2, hs.1])
  have hint : IntervalIntegrable (fun s => |f s|) volume 0 t := hf.abs.intervalIntegrable
  rw [Prod.norm_def, max_le_iff]
  constructor
  · unfold response
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ hint
    filter_upwards [] with s
    intro hs
    have hnon : 0 ≤ (t-s) * Real.exp (-ε * (t-s)) :=
      mul_nonneg (sub_nonneg.mpr hs.2) (Real.exp_pos _).le
    change ‖f s * ((t-s) * Real.exp (-ε * (t-s)))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnon]
    exact mul_le_of_le_one_right (abs_nonneg _) (hFirst s hs)
  · unfold response
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ hint
    filter_upwards [] with s
    intro hs
    change ‖f s * Real.exp (-ε * (t-s))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hExp s hs)

private theorem inputFacts : Integrable input ∧ (∫ s in Ioi (0 : ℝ), |input s|) = 1 := by
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have habs (s : ℝ) : |input s| = input s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) 1 <;> simp [input, hs]
  refine ⟨hconst.1.integrable_indicator measurableSet_Ioc, ?_⟩
  simp_rw [habs, input, setIntegral_indicator measurableSet_Ioc]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ hs => hs.1
  rw [inter_eq_right.mpr hsub, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp

private theorem largeResponse (K : ℝ) :
    ∃ ε t : ℝ, 0 < ε ∧ 1 < t ∧ K < ‖response ε input t‖ := by
  let c := Real.exp (-1)
  have hc : 0 < c := Real.exp_pos _
  let t := (max K 0) / c + 2
  have ht : 1 < t := by
    dsimp [t]
    linarith [div_nonneg (le_max_right K 0) hc.le]
  have ht₀ : 0 < t := by linarith
  let ε := 1 / t
  have he : 0 < ε := one_div_pos.mpr ht₀
  have het : ε * t = 1 := by
    dsimp [ε]
    field_simp
  let g := fun s : ℝ => (t-s) * Real.exp (-ε * (t-s))
  have hg : Continuous g := by fun_prop
  have hmin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (t-1) * c ≤ g s := by
    have harg : -1 ≤ -ε * (t-s) := by nlinarith [mul_nonneg he.le hs.1]
    have hexp : c ≤ Real.exp (-ε * (t-s)) := Real.exp_le_exp.mpr harg
    apply mul_le_mul (by linarith [hs.2]) hexp hc.le
    linarith [ht, hs.2]
  have hi : (t-1)*c ≤ ∫ s in 0..1, g s := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun _ : ℝ => (t-1)*c) (g := g)
      intervalIntegrable_const (hg.intervalIntegrable _ _) hmin
    simpa using h
  have hfirst : (response ε input t).1 = ∫ s in 0..1, g s := by
    change (∫ s in 0..t, input s * g s) = _
    have hfun : (fun s => input s * g s) = (Ioc (0 : ℝ) 1).indicator g := by
      funext s
      by_cases hs : s ∈ Ioc (0 : ℝ) 1 <;> simp [input, hs]
    rw [hfun, intervalIntegral.integral_of_le ht₀.le,
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (show Ioc (0 : ℝ) 1 ⊆ Ioc 0 t from fun _ hs =>
        ⟨hs.1, hs.2.trans ht.le⟩),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have htlarge : K < (t-1)*c := by
    have hratio : max K 0 / c * c = max K 0 := div_mul_cancel₀ _ hc.ne'
    dsimp [t]
    nlinarith [le_max_left K 0]
  refine ⟨ε, t, he, ht, ?_⟩
  calc
    K < (t-1)*c := htlarge
    _ ≤ (response ε input t).1 := hfirst.symm ▸ hi
    _ ≤ ‖(response ε input t).1‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖response ε input t‖ := norm_fst_le _

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  refine ⟨?_, inputFacts.1, inputFacts.2, largeResponse⟩
  intro ε hε
  exact ⟨by simp [kernel], kernelDerivative ε, shortBound ε hε⟩
