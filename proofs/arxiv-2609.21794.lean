import OMAStatements.S_arxiv_2609_21794

open MeasureTheory intervalIntegral Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hcont hconc ht0 ht1 hf0 hf1
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hlow1 : ∀ x ∈ Set.Icc (0 : ℝ) t, (x / t) * f t ≤ f x := by
    intro x ⟨hx0, hxt⟩
    have ha : 0 ≤ 1 - x / t := by
      have : x / t ≤ 1 := (div_le_one ht0).mpr hxt
      linarith
    have hb : 0 ≤ x / t := div_nonneg hx0 ht0.le
    have hab : (1 - x / t) + x / t = 1 := by ring
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, h01⟩
    have htmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    have hcomb : (1 - x / t) • (0 : ℝ) + (x / t) • t = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [ht0.ne']
    have hineq := hconc.2 h0mem htmem ha hb hab
    rw [hcomb] at hineq
    simp only [smul_eq_mul] at hineq
    nlinarith
  have hlow2 : ∀ x ∈ Set.Icc t (1 : ℝ), ((1 - x) / (1 - t)) * f t ≤ f x := by
    intro x ⟨htx, hx1⟩
    have h1t : 0 < 1 - t := by linarith
    have ha : 0 ≤ (1 - x) / (1 - t) := div_nonneg (by linarith) h1t.le
    have hb : 0 ≤ (x - t) / (1 - t) := div_nonneg (by linarith) h1t.le
    have hab : (1 - x) / (1 - t) + (x - t) / (1 - t) = 1 := by
      field_simp [h1t.ne']; ring
    have htmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨h01, le_rfl⟩
    have hcomb : ((1 - x) / (1 - t)) • t + ((x - t) / (1 - t)) • (1 : ℝ) = x := by
      simp only [smul_eq_mul, mul_one]
      field_simp [h1t.ne']; ring
    have hineq := hconc.2 htmem h1mem ha hb hab
    rw [hcomb] at hineq
    simp only [smul_eq_mul] at hineq
    nlinarith
  have hint1 : (∫ x in (0 : ℝ)..t, (x / t) * f t) = t / 2 * f t := by
    have hfun : (fun x : ℝ => (x / t) * f t) = fun x => (f t / t) * x := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_id]
    field_simp [ht0.ne']; ring
  have hint2 : (∫ x in t..(1 : ℝ), ((1 - x) / (1 - t)) * f t) = (1 - t) / 2 * f t := by
    have h1t : 1 - t ≠ 0 := by linarith
    have hfun : (fun x : ℝ => ((1 - x) / (1 - t)) * f t) =
        fun x => (f t / (1 - t)) * (1 - x) := by
      funext x; ring
    have hsub : (∫ x in t..(1 : ℝ), (1 - x)) = (∫ _x in t..(1 : ℝ), (1 : ℝ)) - (∫ x in t..(1 : ℝ), x) :=
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [hfun, intervalIntegral.integral_const_mul, hsub, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, mul_one]
    field_simp [h1t]
    ring
  have hle1 : t / 2 * f t ≤ ∫ x in (0 : ℝ)..t, f x := by
    rw [← hint1]
    exact intervalIntegral.integral_mono_on ht0.le
      (((continuous_id.div_const t).mul continuous_const).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) hlow1
  have hle2 : (1 - t) / 2 * f t ≤ ∫ x in t..(1 : ℝ), f x := by
    rw [← hint2]
    exact intervalIntegral.integral_mono_on ht1.le
      ((((continuous_const.sub continuous_id).div_const (1 - t)).mul continuous_const).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) hlow2
  have hsplit : (∫ x in (0 : ℝ)..t, f x) + (∫ x in t..(1 : ℝ), f x) = ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  linarith
