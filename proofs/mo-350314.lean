import OMAStatements.S_mo_350314

open MeasureTheory

private lemma fderiv_sub_bound {n : ℕ} {f : OMA.S_mo_350314.Vector n → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (x : OMA.S_mo_350314.Vector n) :
    ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ M * ‖x‖ := by
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := fderiv ℝ f)
    (fun y _ => hDf y) (fun y _ => hM y) convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  simpa using h

private lemma taylor_rem_bound {n : ℕ} {f : OMA.S_mo_350314.Vector n → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (x : OMA.S_mo_350314.Vector n) :
    |f x - f 0 - fderiv ℝ f 0 x| ≤ M * ‖x‖ ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (ContinuousLinearMap.opNorm_nonneg _) (hM 0)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  let g : OMA.S_mo_350314.Vector n → ℝ := fun y => f y - f 0 - fderiv ℝ f 0 y
  have hg_fderiv : ∀ y, HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f 0) y := fun y => by
    have h1 : HasFDerivAt f (fderiv ℝ f y) y := (hf_diff y).hasFDerivAt
    have h3 : HasFDerivAt (fderiv ℝ f 0) (fderiv ℝ f 0) y := (fderiv ℝ f 0).hasFDerivAt
    exact (h1.sub_const (f 0)).sub h3
  have hg_diff : ∀ y ∈ Metric.closedBall (0 : OMA.S_mo_350314.Vector n) ‖x‖,
      DifferentiableAt ℝ g y := fun y _ => (hg_fderiv y).differentiableAt
  have hg_bound : ∀ y ∈ Metric.closedBall (0 : OMA.S_mo_350314.Vector n) ‖x‖,
      ‖fderiv ℝ g y‖ ≤ M * ‖x‖ := fun y hy => by
    rw [(hg_fderiv y).fderiv]
    have hy' : ‖y‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact (fderiv_sub_bound hf hM y).trans (mul_le_mul_of_nonneg_left hy' hM0)
  have h0_mem : (0 : OMA.S_mo_350314.Vector n) ∈ Metric.closedBall (0 : OMA.S_mo_350314.Vector n) ‖x‖ := by
    simp [Metric.mem_closedBall]
  have hx_mem : x ∈ Metric.closedBall (0 : OMA.S_mo_350314.Vector n) ‖x‖ := by
    simp [Metric.mem_closedBall]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound
    (convex_closedBall (0 : OMA.S_mo_350314.Vector n) ‖x‖) h0_mem hx_mem
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at h
  calc |f x - f 0 - fderiv ℝ f 0 x| ≤ M * ‖x‖ * ‖x‖ := h
    _ = M * ‖x‖ ^ 2 := by ring

private lemma moment_one_two_le_three {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → ℝ}
    (hu0 : ∀ ω, 0 ≤ u ω)
    (h1 : Integrable u μ) (h2 : Integrable (fun ω => u ω ^ 2) μ)
    (h3 : Integrable (fun ω => u ω ^ 3) μ) :
    (∫ ω, u ω ∂μ) * (∫ ω, u ω ^ 2 ∂μ) ≤ ∫ ω, u ω ^ 3 ∂μ := by
  set a := ∫ ω, u ω ∂μ
  set b := ∫ ω, u ω ^ 2 ∂μ
  set c := ∫ ω, u ω ^ 3 ∂μ
  have ha0 : 0 ≤ a := integral_nonneg hu0
  have hb0 : 0 ≤ b := integral_nonneg fun ω => sq_nonneg (u ω)
  have hc0 : 0 ≤ c := integral_nonneg fun ω => pow_nonneg (hu0 ω) 3
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · rw [← ha_eq, zero_mul]; exact hc0
  · have hq1 : 0 ≤ ∫ ω, (u ω ^ 2 - 2 * a * u ω + a ^ 2) ∂μ :=
      integral_nonneg fun ω => show (0 : ℝ) ≤ _ by nlinarith [sq_nonneg (u ω - a)]
    have hsub1 : Integrable (fun ω => u ω ^ 2 - 2 * a * u ω) μ := h2.sub (h1.const_mul (2 * a))
    have hq1_eval : ∫ ω, (u ω ^ 2 - 2 * a * u ω + a ^ 2) ∂μ = b - a ^ 2 := by
      rw [integral_add hsub1 (integrable_const (a ^ 2)),
          integral_sub h2 (h1.const_mul (2 * a)), integral_const_mul, integral_const]
      simp [a, b]; ring
    have hab : a ^ 2 ≤ b := by linarith
    have hq2 : 0 ≤ ∫ ω, (a ^ 2 * u ω ^ 3 - 2 * a * b * u ω ^ 2 + b ^ 2 * u ω) ∂μ :=
      integral_nonneg fun ω => show (0 : ℝ) ≤ _ by
        have hsq : 0 ≤ (a * u ω - b) ^ 2 := sq_nonneg _
        have hmul : 0 ≤ u ω * (a * u ω - b) ^ 2 := mul_nonneg (hu0 ω) hsq
        linarith
    have hsub2 : Integrable (fun ω => a ^ 2 * u ω ^ 3 - 2 * a * b * u ω ^ 2) μ :=
      (h3.const_mul (a ^ 2)).sub (h2.const_mul (2 * a * b))
    have hq2_eval : ∫ ω, (a ^ 2 * u ω ^ 3 - 2 * a * b * u ω ^ 2 + b ^ 2 * u ω) ∂μ =
        a ^ 2 * c - a * b ^ 2 := by
      rw [integral_add hsub2 (h1.const_mul (b ^ 2)),
          integral_sub (h3.const_mul (a ^ 2)) (h2.const_mul (2 * a * b)),
          integral_const_mul, integral_const_mul, integral_const_mul]
      simp [a, b, c]; ring
    have hbc : b ^ 2 ≤ a * c := by nlinarith
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_350314.main := by
  intro n Ω _ μ _ Z f M hZ hmean hf hM i
  have hM0 : 0 ≤ M := le_trans (ContinuousLinearMap.opNorm_nonneg _) (hM 0)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hDf_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hf_cont : Continuous f := hf_diff.continuous
  have hDf_cont : Continuous (fderiv ℝ f) := hDf_diff.continuous
  have hZ1 : MemLp Z 1 μ := hZ.mono_exponent (by norm_num)
  have hZ2 : MemLp Z 2 μ := hZ.mono_exponent (by norm_num)
  have hZ_int : Integrable Z μ := memLp_one_iff_integrable.mp hZ1
  have hZ_asm : AEStronglyMeasurable Z μ := hZ_int.aestronglyMeasurable
  have hnorm1 : Integrable (fun ω => ‖Z ω‖) μ := hZ_int.norm
  have hnorm2 : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := by
    simpa [Real.rpow_two] using hZ2.integrable_norm_rpow (by norm_num) (by norm_num)
  have hnorm3 : Integrable (fun ω => ‖Z ω‖ ^ 3) μ := by
    simpa using hZ.integrable_norm_pow (by norm_num)
  have hZi_le : ∀ ω, |Z ω i| ≤ ‖Z ω‖ := fun ω => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) i
  have hZi_int : Integrable (fun ω => Z ω i) μ := by
    change Integrable (fun ω => (EuclideanSpace.proj (𝕜 := ℝ) i) (Z ω)) μ
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hZ_int
  have hZi_mean : ∫ ω, Z ω i ∂μ = 0 := by
    change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) i) (Z ω) ∂μ = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hZ_int, hmean, map_zero]
  have hcov_int : Integrable (fun ω => (Z ω i) • Z ω) μ := by
    refine hnorm2.mono' (hZi_int.aestronglyMeasurable.smul hZ_asm) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := hZi_le ω
    have h2 : 0 ≤ ‖Z ω‖ := norm_nonneg _
    nlinarith
  set v : OMA.S_mo_350314.Vector n := ∫ s, (Z s i) • Z s ∂μ
  have hv_norm : ‖v‖ ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
    calc ‖v‖ ≤ ∫ ω, ‖(Z ω i) • Z ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
        refine integral_mono hcov_int.norm hnorm2 fun ω => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have h1 := hZi_le ω
        have h2 : 0 ≤ ‖Z ω‖ := norm_nonneg _
        nlinarith
  let rem1 : Ω → ℝ := fun ω => Z ω i * (f (Z ω) - f 0 - fderiv ℝ f 0 (Z ω))
  let rem2 : Ω → ℝ := fun ω => (fderiv ℝ f (Z ω) - fderiv ℝ f 0) v
  have hrem1_bound : ∀ ω, ‖rem1 ω‖ ≤ M * ‖Z ω‖ ^ 3 := fun ω => by
    simp only [rem1, Real.norm_eq_abs, abs_mul]
    have h1 := hZi_le ω
    have h2 := taylor_rem_bound hf hM (Z ω)
    have h3 : 0 ≤ |Z ω i| := abs_nonneg _
    have h4 : 0 ≤ ‖Z ω‖ := norm_nonneg _
    have h5 : 0 ≤ M * ‖Z ω‖ ^ 2 := mul_nonneg hM0 (sq_nonneg _)
    calc |Z ω i| * |f (Z ω) - f 0 - fderiv ℝ f 0 (Z ω)|
        ≤ ‖Z ω‖ * (M * ‖Z ω‖ ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) h4
      _ = M * ‖Z ω‖ ^ 3 := by ring
  have hrem1_int : Integrable rem1 μ := by
    have hcont : Continuous (fun x : OMA.S_mo_350314.Vector n => f x - f 0 - fderiv ℝ f 0 x) :=
      (hf_cont.sub continuous_const).sub (fderiv ℝ f 0).continuous
    have hasm : AEStronglyMeasurable rem1 μ :=
      hZi_int.aestronglyMeasurable.mul (hcont.comp_aestronglyMeasurable hZ_asm)
    exact (hnorm3.const_mul M).mono' hasm (Filter.Eventually.of_forall hrem1_bound)
  have hrem2_bound : ∀ ω, ‖rem2 ω‖ ≤ (M * ‖v‖) * ‖Z ω‖ := fun ω => by
    simp only [rem2]
    calc ‖(fderiv ℝ f (Z ω) - fderiv ℝ f 0) v‖
        ≤ ‖fderiv ℝ f (Z ω) - fderiv ℝ f 0‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖Z ω‖) * ‖v‖ := mul_le_mul_of_nonneg_right (fderiv_sub_bound hf hM (Z ω)) (norm_nonneg _)
      _ = (M * ‖v‖) * ‖Z ω‖ := by ring
  have hrem2_int : Integrable rem2 μ := by
    have hcont : Continuous (fun x : OMA.S_mo_350314.Vector n => (fderiv ℝ f x - fderiv ℝ f 0) v) :=
      (hDf_cont.sub continuous_const).clm_apply continuous_const
    have hasm : AEStronglyMeasurable rem2 μ := hcont.comp_aestronglyMeasurable hZ_asm
    exact (hnorm1.const_mul (M * ‖v‖)).mono' hasm (Filter.Eventually.of_forall hrem2_bound)
  have hlin_int : Integrable (fun ω => Z ω i * fderiv ℝ f 0 (Z ω)) μ := by
    have heq : (fun ω => Z ω i * fderiv ℝ f 0 (Z ω)) = fun ω => fderiv ℝ f 0 ((Z ω i) • Z ω) := by
      ext ω; rw [map_smul, smul_eq_mul]
    rw [heq]
    exact (fderiv ℝ f 0).integrable_comp hcov_int
  have hlin_eval : ∫ ω, Z ω i * fderiv ℝ f 0 (Z ω) ∂μ = fderiv ℝ f 0 v := by
    have heq : (fun ω => Z ω i * fderiv ℝ f 0 (Z ω)) = fun ω => fderiv ℝ f 0 ((Z ω i) • Z ω) := by
      ext ω; rw [map_smul, smul_eq_mul]
    rw [heq, (fderiv ℝ f 0).integral_comp_comm hcov_int]
  have h_lhs : ∫ ω, Z ω i * f (Z ω) ∂μ = fderiv ℝ f 0 v + ∫ ω, rem1 ω ∂μ := by
    have heq : (fun ω => Z ω i * f (Z ω)) =
        fun ω => (Z ω i * f 0 + Z ω i * fderiv ℝ f 0 (Z ω)) + rem1 ω := by
      ext ω; simp only [rem1]; ring
    have hsum_int : Integrable (fun ω => Z ω i * f 0 + Z ω i * fderiv ℝ f 0 (Z ω)) μ :=
      (hZi_int.mul_const (f 0)).add hlin_int
    rw [heq, integral_add hsum_int hrem1_int,
        integral_add (hZi_int.mul_const (f 0)) hlin_int, integral_mul_const, hZi_mean,
        zero_mul, zero_add, hlin_eval]
  have h_rhs : ∫ ω, fderiv ℝ f (Z ω) v ∂μ = fderiv ℝ f 0 v + ∫ ω, rem2 ω ∂μ := by
    have heq : (fun ω => fderiv ℝ f (Z ω) v) = fun ω => fderiv ℝ f 0 v + rem2 ω := by
      ext ω; simp [rem2]
    rw [heq, integral_add (integrable_const _) hrem2_int, integral_const]
    simp
  rw [h_lhs, h_rhs]
  have hsub : (fderiv ℝ f 0 v + ∫ ω, rem1 ω ∂μ) - (fderiv ℝ f 0 v + ∫ ω, rem2 ω ∂μ) =
      (∫ ω, rem1 ω ∂μ) - (∫ ω, rem2 ω ∂μ) := by ring
  rw [hsub]
  have h1_est : |∫ ω, rem1 ω ∂μ| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    calc |∫ ω, rem1 ω ∂μ| = ‖∫ ω, rem1 ω ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖rem1 ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, M * ‖Z ω‖ ^ 3 ∂μ := integral_mono hrem1_int.norm (hnorm3.const_mul M) hrem1_bound
      _ = M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := integral_const_mul _ _
  have h2_est : |∫ ω, rem2 ω ∂μ| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    calc |∫ ω, rem2 ω ∂μ| = ‖∫ ω, rem2 ω ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖rem2 ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (M * ‖v‖) * ‖Z ω‖ ∂μ :=
        integral_mono hrem2_int.norm (hnorm1.const_mul (M * ‖v‖)) hrem2_bound
      _ = M * ‖v‖ * ∫ ω, ‖Z ω‖ ∂μ := by rw [integral_const_mul]
      _ ≤ M * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) * (∫ ω, ‖Z ω‖ ∂μ) := by
        have h_nonneg : 0 ≤ ∫ ω, ‖Z ω‖ ∂μ := integral_nonneg fun ω => norm_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_norm hM0) h_nonneg
      _ = M * ((∫ ω, ‖Z ω‖ ∂μ) * (∫ ω, ‖Z ω‖ ^ 2 ∂μ)) := by ring
      _ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ :=
        mul_le_mul_of_nonneg_left (moment_one_two_le_three (fun ω => norm_nonneg _) hnorm1 hnorm2 hnorm3) hM0
  calc |(∫ ω, rem1 ω ∂μ) - (∫ ω, rem2 ω ∂μ)|
      ≤ |∫ ω, rem1 ω ∂μ| + |∫ ω, rem2 ω ∂μ| := abs_sub _ _
    _ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ + M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := add_le_add h1_est h2_est
    _ = 2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by ring
