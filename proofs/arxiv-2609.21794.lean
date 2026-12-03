import OMAStatements.S_arxiv_2609_21794

open MeasureTheory intervalIntegral Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hf hconc ht0 ht1 h0 h1
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  -- lower bound on [0, t]
  have hleft : ∀ x ∈ Icc (0 : ℝ) t, f t / t * x ≤ f x := by
    intro x hx
    have hx1 : x / t ≤ 1 := (div_le_one ht0).mpr hx.2
    have := hconc.2 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show t ∈ Icc (0:ℝ) 1 from ⟨ht0.le, ht1.le⟩) (show 0 ≤ 1 - x / t by linarith)
      (show 0 ≤ x / t from div_nonneg hx.1 ht0.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    have hxt : x / t * t = x := div_mul_cancel₀ x ht0.ne'
    rw [hxt] at this
    have : f t / t * x = x / t * f t := by ring
    nlinarith [div_nonneg hx.1 ht0.le, sub_nonneg.mpr hx1]
  have hright : ∀ x ∈ Icc t 1, f t / (1 - t) * (1 - x) ≤ f x := by
    intro x hx
    have h1t : 0 < 1 - t := by linarith
    have hl : (1 - x) / (1 - t) ≤ 1 := (div_le_one h1t).mpr (by linarith [hx.1])
    have hnn : 0 ≤ (1 - x) / (1 - t) := div_nonneg (by linarith [hx.2]) h1t.le
    have := hconc.2 (show t ∈ Icc (0:ℝ) 1 from ⟨ht0.le, ht1.le⟩)
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hnn
      (show 0 ≤ 1 - (1 - x) / (1 - t) by linarith) (by ring)
    simp only [smul_eq_mul, mul_one] at this
    have hxt : (1 - x) / (1 - t) * t + (1 - (1 - x) / (1 - t)) = x := by field_simp; ring
    rw [hxt] at this
    have : f t / (1 - t) * (1 - x) = (1 - x) / (1 - t) * f t := by ring
    nlinarith [sub_nonneg.mpr hl]
  have hA : ∫ x in (0:ℝ)..t, f t / t * x ≤ ∫ x in (0:ℝ)..t, f x :=
    integral_mono_on ht0.le (Continuous.intervalIntegrable (by fun_prop) _ _) (hint 0 t) hleft
  have hB : ∫ x in t..(1:ℝ), f t / (1 - t) * (1 - x) ≤ ∫ x in t..(1:ℝ), f x :=
    integral_mono_on ht1.le (Continuous.intervalIntegrable (by fun_prop) _ _) (hint t 1) hright
  have eA : ∫ x in (0:ℝ)..t, f t / t * x = f t * t / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; field_simp; ring
  have eB : ∫ x in t..(1:ℝ), f t / (1 - t) * (1 - x) = f t * (1 - t) / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    have h1t : (1 - t) ≠ 0 := by linarith
    simp only [smul_eq_mul, mul_one]
    field_simp
    ring
  rw [← integral_add_adjacent_intervals (hint 0 t) (hint t 1)]
  linarith
