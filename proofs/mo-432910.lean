import OMAStatements.S_mo_432910

open OMA.S_mo_432910

theorem OMA.solution : type_of% @OMA.S_mo_432910.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p L g hL hg0 hiso
    have h0L : |g L - p| = L := by
      have h := hiso L ⟨le_of_lt hL, le_rfl⟩ 0 ⟨le_rfl, le_of_lt hL⟩
      rw [Real.dist_eq, Real.dist_eq, hg0, sub_zero, abs_of_pos hL] at h
      exact h
    rcases abs_cases (g L - p) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · refine ⟨right, fun t ht => ?_⟩
      have h1 : |g t - p| = t := by
        have h := hiso t ht 0 ⟨le_rfl, le_of_lt hL⟩
        rw [Real.dist_eq, Real.dist_eq, hg0, sub_zero, abs_of_nonneg ht.1] at h
        exact h
      have h2 : |g L - g t| = L - t := by
        have h := hiso L ⟨le_of_lt hL, le_rfl⟩ t ht
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
        exact h
      change g t = p + t * 1
      rcases abs_cases (g t - p) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases (g L - g t) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      linarith
    · refine ⟨left, fun t ht => ?_⟩
      have h1 : |g t - p| = t := by
        have h := hiso t ht 0 ⟨le_rfl, le_of_lt hL⟩
        rw [Real.dist_eq, Real.dist_eq, hg0, sub_zero, abs_of_nonneg ht.1] at h
        exact h
      have h2 : |g L - g t| = L - t := by
        have h := hiso L ⟨le_of_lt hL, le_rfl⟩ t ht
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
        exact h
      change g t = p + t * (-1)
      rcases abs_cases (g t - p) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases (g L - g t) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      linarith
  · simp [angle, left, right]
  · rintro ⟨c, hc0, hc1, hcont⟩
    have hf0 : angle left (c 0) = 0 := by
      rw [hc0]; simp [angle, left]
    have hf1 : angle left (c 1) = Real.pi := by
      rw [hc1]; simp [angle, left, right]
    have hmem : Real.pi / 2 ∈ Set.Icc (angle left (c 0)) (angle left (c 1)) := by
      rw [hf0, hf1]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) (hcont left) hmem
    have habs : (c t).val = 1 ∨ (c t).val = -1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (c t).2
    rcases habs with h1 | hm1
    · have : angle left (c t) = Real.pi := by
        dsimp only [angle, left]; rw [h1]; norm_num
      linarith [Real.pi_pos]
    · have : angle left (c t) = 0 := by
        dsimp only [angle, left]; rw [hm1]; norm_num
      linarith [Real.pi_pos]
