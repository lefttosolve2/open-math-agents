import OMAStatements.S_mo_203497

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_203497.main := by
  rintro ⟨W, hW⟩
  have hp : (2 * π) ≠ 0 := by positivity
  set h : AddCircle (2 * π) := ((π : ℝ) : AddCircle (2 * π)) with hh
  have hhn : ‖h‖ = π := by
    have := AddCircle.norm_half_period_eq (p := 2 * π)
    rw [abs_of_pos (by positivity)] at this
    simpa [hh, mul_div_cancel_left₀] using this
  set w := W 0 h (1/2) with hw
  have h1 : ‖w‖ ≤ π / 2 := by
    have := hW 0 h (1/2) (by norm_num) (by norm_num) 0
    rw [dist_zero_left, dist_self, dist_zero_left] at this
    nlinarith [hhn]
  have h2 := hW 0 h (1/2) (by norm_num) (by norm_num) (w + h)
  have hd1 : dist (w + h) w = π := by
    rw [dist_eq_norm]; simp [hhn]
  have hd2 : dist (w + h) h = ‖w‖ := by
    rw [dist_eq_norm]; simp
  have hd3 : dist (w + h) 0 = ‖w + h‖ := by
    rw [dist_zero_right]
  have key : ‖w + h‖ ≤ π - ‖w‖ := by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective w
    set s := r - round ((2 * π)⁻¹ * r) * (2 * π) with hs
    have hws : w = ((s : ℝ) : AddCircle (2 * π)) := by
      have hz : (((round ((2 * π)⁻¹ * r) : ℤ) : ℝ) * (2 * π) : ℝ) = (round ((2 * π)⁻¹ * r)) • (2 * π) := by
        simp
      have h0 : ((((round ((2 * π)⁻¹ * r) : ℤ) : ℝ) * (2 * π) : ℝ) : AddCircle (2 * π)) = 0 :=
        (AddCircle.coe_eq_zero_iff _).2 ⟨round ((2 * π)⁻¹ * r), hz.symm⟩
      rw [← hr, hs, AddCircle.coe_sub, h0, sub_zero]
    have hns : ‖w‖ = |s| := by
      rw [← hr]
      exact AddCircle.norm_eq (2 * π)
    have hsb : |s| ≤ π / 2 := hns ▸ h1
    have hper : (((2 * π : ℝ)) : AddCircle (2 * π)) = 0 := AddCircle.coe_period _
    have hsh : w + h = ((s + π : ℝ) : AddCircle (2 * π)) := by
      rw [hws, hh, AddCircle.coe_add]
    have hnorm : ∀ t : ℝ, |t| ≤ π → ‖((t : ℝ) : AddCircle (2 * π))‖ = |t| := by
      intro t ht
      rw [AddCircle.norm_coe_eq_abs_iff _ hp]
      rw [abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
      linarith
    have hb := abs_le.1 hsb
    have hpi := Real.pi_pos
    rcases le_or_gt s 0 with hs0 | hs0
    · have e1 : |s + π| = s + π := abs_of_nonneg (by linarith)
      rw [hsh, hnorm _ (by rw [e1]; linarith), e1, hns, abs_of_nonpos hs0]
      linarith
    · have : w + h = (((s - π : ℝ)) : AddCircle (2 * π)) := by
        rw [hsh]
        have e : s + π = (s - π) + 2 * π := by ring
        rw [e, AddCircle.coe_add, hper, add_zero]
      have e1 : |s - π| = π - s := by rw [abs_of_nonpos (by linarith)]; ring
      rw [this, hnorm _ (by rw [e1]; linarith), e1, hns, abs_of_pos hs0]
  rw [← hw] at h2
  rw [hd1, hd2, hd3] at h2
  have := Real.pi_pos
  nlinarith
