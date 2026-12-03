import OMAStatements.S_mo_121134

namespace OMA.P_mo_121134

open MeasureTheory Set

theorem solution : type_of% @OMA.S_mo_121134.main := by
  intro hint
  have hint_sub : IntegrableOn (fun k : ℝ => 1 / (1 - k ^ 2)) (Ioc (1 / 2) 1) volume :=
    hint.1.mono_set (Ioc_subset_Ioc_right (by norm_num))
  -- On `(1/2, 1)`, `0 < 1 - k^2 = (1 - k)(1 + k) ≤ 2 (1 - k)`, so `(1/2) * (1 - k)⁻¹ ≤ 1 / (1 - k^2)`.
  have hinv_int : IntegrableOn (fun k : ℝ => (1 - k)⁻¹) (Ioc (1 / 2 : ℝ) 1) volume := by
    have hdom : IntegrableOn (fun k : ℝ => 2 * (1 / (1 - k ^ 2))) (Ioc (1 / 2 : ℝ) 1) volume :=
      hint_sub.const_mul 2
    refine Integrable.mono' hdom ?_ ?_
    · exact (measurable_const.sub measurable_id).inv.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
      rcases hk with ⟨hk1, hk2⟩
      by_cases hklt : k < 1
      · have hpos1 : 0 < 1 - k := by linarith
        have hpos2 : 0 < 1 + k := by linarith
        have hpos3 : 0 < 1 - k ^ 2 := by nlinarith
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos1)]
        have hle : 1 - k ^ 2 ≤ 2 * (1 - k) := by nlinarith
        rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ hpos1 hpos3]
        nlinarith
      · have hk_eq : k = 1 := le_antisymm hk2 (le_of_not_gt hklt)
        subst hk_eq
        simp
  -- Contradiction: `∫_{1/2}^1 (1 - k)⁻¹ = ∞`!
  -- Actually, even simpler: translate by `u = 1 - k`, then `IntegrableOn (fun u => u⁻¹) (Ioo 0 (1/2))`!
  have hlog_unbdd : ∀ M : ℝ, ∃ a ∈ Ioo (1 / 2 : ℝ) 1,
      M < ∫ k in (1 / 2 : ℝ)..a, (1 - k)⁻¹ := by
    intro M
    let t : ℝ := min (1 / 4) (Real.exp (-|M| - 2))
    have ht_pos : 0 < t := lt_min (by norm_num) (Real.exp_pos _)
    have ht_le : t ≤ 1 / 4 := min_le_left _ _
    have ht_exp : t ≤ Real.exp (-|M| - 2) := min_le_right _ _
    let a : ℝ := 1 - t
    refine ⟨a, ⟨by linarith, by linarith⟩, ?_⟩
    have hderiv : ∀ k ∈ uIcc (1 / 2 : ℝ) a,
        HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (1 - k)⁻¹ k := by
      intro k hk
      rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ a)] at hk
      have hne : 1 - k ≠ 0 := by linarith [hk.2]
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) k := by
        simpa using (hasDerivAt_id k).const_sub (1 : ℝ)
      have h2 := (h1.log hne).fun_neg
      simpa [div_eq_mul_inv] using h2
    have hcont : ContinuousOn (fun k : ℝ => (1 - k)⁻¹) (uIcc (1 / 2 : ℝ) a) := by
      rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ a)]
      exact (continuousOn_const.sub continuousOn_id).inv₀ fun k hk => by
        change 1 - k ≠ 0
        linarith [hk.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    have hlog_t : Real.log t ≤ -|M| - 2 := by
      rw [← Real.log_exp (-|M| - 2)]
      exact Real.log_le_log ht_pos ht_exp
    have hlog_half : Real.log (1 / 2 : ℝ) ≥ -1 := by
      have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      rw [← Real.log_exp (-1)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have hsub : 1 - a = t := by dsimp only [a]; ring
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, hhalf]
    linarith [le_abs_self M]
  obtain ⟨a, ⟨ha1, ha2⟩, hgt⟩ := hlog_unbdd (∫ k in Ioc (1 / 2 : ℝ) 1, (1 - k)⁻¹)
  have hle : (∫ k in (1 / 2 : ℝ)..a, (1 - k)⁻¹) ≤ ∫ k in Ioc (1 / 2 : ℝ) 1, (1 - k)⁻¹ := by
    rw [intervalIntegral.integral_of_le ha1.le]
    refine setIntegral_mono_set hinv_int ?_ (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ha2.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    exact inv_nonneg.mpr (by linarith [hk.2])
  linarith

end OMA.P_mo_121134

theorem OMA.solution : type_of% @OMA.S_mo_121134.main :=
  OMA.P_mo_121134.solution
