import OMAStatements.S_mo_121134

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro h
  have h2 : IntervalIntegrable (fun k : ℝ => 1/(1-k^2) * (-(1+k))) MeasureTheory.volume (1/2) (3/2) :=
    h.mul_continuousOn (by fun_prop)
  have h3 : IntervalIntegrable (fun x : ℝ => (x - 1)⁻¹) MeasureTheory.volume (1/2) (3/2) := by
    refine h2.congr (fun x hx => ?_)
    simp only [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 3/2), Set.mem_Ioc] at hx
    by_cases hx1 : x = 1
    · subst hx1; norm_num
    · have : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      have : 1 + x ≠ 0 := by linarith
      have : 1 - x^2 ≠ 0 := by
        have : 1 - x^2 = -(x-1)*(1+x) := by ring
        rw [this]; exact mul_ne_zero (neg_ne_zero.mpr ‹_›) ‹_›
      field_simp; ring
  rw [intervalIntegrable_sub_inv_iff] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · apply h3; rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num
