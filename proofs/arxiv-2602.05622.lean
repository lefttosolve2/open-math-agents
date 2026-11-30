import OMAStatements.S_arxiv_2602_05622

open scoped BigOperators

private lemma harmonicRun (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    HasSum (fun n : ℕ => q ^ (n + 1) * (1 - q) * (harmonic (n + 1) : ℝ))
      (-Real.log (1 - q)) := by
  have logSeries := Real.hasSum_pow_div_log_of_abs_lt_one (abs_of_pos hq ▸ hq')
  have geom := hasSum_geometric_of_lt_one hq.le hq'
  have logNorm : Summable (fun n : ℕ => ‖q ^ (n + 1) / (n + 1 : ℝ)‖) := by
    apply logSeries.summable.congr
    intro n
    exact (Real.norm_of_nonneg (by positivity)).symm
  have geomNorm : Summable (fun n : ℕ => ‖q ^ n‖) := by
    apply geom.summable.congr
    intro n
    exact (Real.norm_of_nonneg (by positivity)).symm
  have series := (hasSum_sum_range_mul_of_summable_norm logNorm geomNorm).mul_left (1 - q)
  rw [logSeries.tsum_eq, geom.tsum_eq] at series
  have hterms (n : ℕ) : q ^ (n + 1) * (1 - q) * (harmonic (n + 1) : ℝ) =
      (1 - q) * ∑ i ∈ Finset.range (n + 1), q ^ (i + 1) / (i + 1 : ℝ) * q ^ (n - i) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have he : i + 1 + (n - i) = n + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [← he, pow_add]
    push_cast
    ring
  have hval : (1 - q) * (-Real.log (1 - q) * (1 - q)⁻¹) = -Real.log (1 - q) := by
    field_simp [sub_ne_zero.mpr hq'.ne']
  simpa only [← hterms, hval] using series

private lemma shiftedGeom (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    HasSum (fun n : ℕ => q ^ (n + 1)) (q / (1 - q)) := by
  simpa only [pow_succ', div_eq_mul_inv] using
    (hasSum_geometric_of_lt_one hq hq').mul_left q

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp hp' hlo hhi ha _
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have hq' : 1 - p < 1 := by linarith
  have cost := (shiftedGeom p hp.le hp').add (shiftedGeom (1 - p) hq.le hq')
  refine ⟨?_, by simpa only [sub_sub_cancel] using cost, ?_⟩
  · have h := ((harmonicRun p hp hp').sub (harmonicRun (1 - p) hq hq')).mul_left τ
    have hterm (n : ℕ) :
        τ * (p ^ (n + 1) * (1 - p) * (harmonic (n + 1) : ℝ) -
          (1 - p) ^ (n + 1) * (1 - (1 - p)) * (harmonic (n + 1) : ℝ)) =
        τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ) := by
      rw [sub_sub_cancel]
      ring
    have hlog : -Real.log (1 - p) - -Real.log (1 - (1 - p)) = Real.log (p / (1 - p)) := by
      rw [Real.log_div hp.ne' hq.ne', sub_sub_cancel]
      ring
    simpa only [hterm, hlog] using h
  · have hd : 0 < 1 - α := sub_pos.mpr ha
    have h₁ : p / (1 - p) ≤ p / (1 - α) :=
      div_le_div_of_nonneg_left hp.le hd (by linarith)
    have h₂ : (1 - p) / p ≤ (1 - p) / (1 - α) :=
      div_le_div_of_nonneg_left hq.le hd hlo
    apply add_le_add (le_refl (1 : ℝ))
    calc
      _ ≤ p / (1 - α) + (1 - p) / (1 - α) := add_le_add h₁ h₂
      _ = _ := by rw [← add_div]; ring
