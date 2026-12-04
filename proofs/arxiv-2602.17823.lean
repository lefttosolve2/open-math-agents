import OMAStatements.S_arxiv_2602_17823

open OMA.S_arxiv_2602_17823

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _ _ _ _ hD hd hc x κ r hκ hr
  let J : ℝ →L[ℝ] State n := ContinuousLinearMap.toSpanSingleton ℝ κ
  let p (q : ℝ) := x + q • κ
  have hp (q : ℝ) : HasFDerivAt p J q := J.hasFDerivAt.const_add x
  have hf (q : ℝ) : HasDerivAt (fun q => h (p q)) (D (p q) κ) q := by
    have hh := ((hd (p q)).comp q (hp q)).hasDerivAt
    simpa only [J, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hh
  have hcont' : Continuous (fun q => D (p q) κ) := by
    unfold p
    fun_prop
  have hcont : Continuous (fun q => D (p q) κ - c κ) := by
    unfold p
    fun_prop
  constructor
  · change h (p r) - h x - r * c κ = ∫ q in (0 : ℝ)..r, (D (p q) κ - c κ)
    rw [intervalIntegral.integral_sub (hcont'.intervalIntegrable 0 r) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hf q) (hcont'.intervalIntegrable 0 r)]
    simp [p, smul_eq_mul]
  · simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_on hr (hcont.intervalIntegrable 0 r)
        ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).intervalIntegrable 0 r)
        (fun q _ => sub_nonpos.mpr (hc (p q) κ hκ))
