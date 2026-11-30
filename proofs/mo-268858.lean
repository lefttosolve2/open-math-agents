import OMAStatements.S_mo_268858

open MeasureTheory Filter Topology OMA.S_mo_268858

private theorem moment_nonneg (k : ℕ) (a : ℝ) : 0 ≤ moment k a :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

private theorem moment_le (k : ℕ) (a : ℝ) (ha : 0 ≤ a) : moment k a ≤ Real.exp a := by
  let μ : Measure (Sphere k) := uniformSphere k
  have : IsProbabilityMeasure μ := (uniformSphere k).prop
  change ∫ x : Sphere k, Real.exp (a * x.val 0) ∂μ ≤ Real.exp a
  have hc : (∫ _ : Sphere k, Real.exp a ∂μ) = Real.exp a := by simp
  rw [← hc]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun x ↦ by
      have hn : ‖x.val‖ = 1 := by
        have h := x.property
        simpa only [Metric.mem_sphere, dist_zero_right] using h
      have hx : x.val 0 ≤ 1 :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs, hn] using PiLp.norm_apply_le x.val 0)
      apply Real.exp_le_exp.mpr
      simpa using mul_le_mul_of_nonneg_left hx ha

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268858.main) := by
  intro h
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun k : ℕ ↦ moment k (a (k + 1)) /
      Real.exp (a (k + 1) ^ 2 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ div_nonneg (moment_nonneg _ _) (Real.exp_pos _).le) ?_
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop)))
    intro k
    refine (div_le_div_of_nonneg_right (moment_le _ _ (sq_nonneg _)) (Real.exp_pos _).le).trans ?_
    change Real.exp _ / Real.exp _ ≤ Real.exp (-(k : ℝ))
    rw [← Real.exp_sub, Real.exp_le_exp]
    simp only [a, Nat.cast_add, Nat.cast_one]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    rw [show (((k : ℝ) + 1) ^ 2) ^ 2 / ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ 3 by
      field_simp [hk1.ne']]
    nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hk]
  exact zero_ne_one (tendsto_nhds_unique hzero (h a ha))
