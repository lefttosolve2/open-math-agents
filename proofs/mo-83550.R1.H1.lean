import OMAReductions.R_mo_83550_R1

theorem OMA.solution : OMA.R_mo_83550_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := h (B * (Real.pi / 2))
  refine ⟨N, fun n hn => ?_⟩
  set m : ℤ := round ((n : ℝ) / Real.pi)
  set t : ℝ := (n : ℝ) - m * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hround : |(n : ℝ) / Real.pi - (m : ℝ)| ≤ 1 / 2 := abs_sub_round ((n : ℝ) / Real.pi)
  have ht_le : |t| ≤ Real.pi / 2 := by
    have h1 : |(n : ℝ) / Real.pi - (m : ℝ)| * |Real.pi| ≤ (1 / 2) * Real.pi := by
      rw [abs_of_pos hpi]
      exact mul_le_mul_of_nonneg_right hround hpi.le
    rw [← abs_mul] at h1
    have h2 : ((n : ℝ) / Real.pi - (m : ℝ)) * Real.pi = t := by
      dsimp [t]
      field_simp [hpi.ne']
    rw [h2] at h1
    linarith
  have hsin_eq : |Real.sin (n : ℝ)| = Real.sin |t| := by
    have hn_eq : (n : ℝ) = t + m * Real.pi := by
      dsimp [t]
      ring
    rw [hn_eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hsin_nonneg : 0 ≤ Real.sin |t| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg t) (by linarith)
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (by rwa [abs_of_nonneg ht0] at hsin_nonneg)]
    · rw [abs_of_neg ht0] at hsin_nonneg ⊢
      rw [← abs_neg (Real.sin t), ← Real.sin_neg, abs_of_nonneg hsin_nonneg]
  have hjordan : 2 / Real.pi * |t| ≤ |Real.sin (n : ℝ)| := by
    rw [hsin_eq]
    exact Real.mul_le_sin (abs_nonneg t) ht_le
  have hm := hN n hn m
  have h2pi_pos : 0 < 2 / Real.pi := div_pos two_pos hpi
  have hstep1 : B ≤ (2 / Real.pi) * ((n : ℝ) ^ 2 * |t|) := by
    have := mul_le_mul_of_nonneg_left hm h2pi_pos.le
    have hB : (2 / Real.pi) * (B * (Real.pi / 2)) = B := by
      field_simp [hpi.ne']
    rwa [hB] at this
  have hstep2 : (2 / Real.pi) * ((n : ℝ) ^ 2 * |t|) ≤ (n : ℝ) ^ 2 * |Real.sin (n : ℝ)| := by
    calc
      (2 / Real.pi) * ((n : ℝ) ^ 2 * |t|) = (n : ℝ) ^ 2 * (2 / Real.pi * |t|) := by ring
      _ ≤ (n : ℝ) ^ 2 * |Real.sin (n : ℝ)| :=
        mul_le_mul_of_nonneg_left hjordan (sq_nonneg (n : ℝ))
  exact hstep1.trans hstep2
