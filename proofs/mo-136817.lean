import OMAStatements.S_mo_136817

open OMA.S_mo_136817

theorem OMA.solution : type_of% @OMA.S_mo_136817.main := by
  refine ⟨fun p : ℝ × ℝ => max (2 * p.1 - p.2) (2 * p.2 - p.1), ?_, ?_⟩
  · refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), ?_⟩
    intro x hx y hy a b ha hb hab
    change max (2 * (a * x.1 + b * y.1) - (a * x.2 + b * y.2))
      (2 * (a * x.2 + b * y.2) - (a * x.1 + b * y.1)) ≤
      a * max (2 * x.1 - x.2) (2 * x.2 - x.1) +
        b * max (2 * y.1 - y.2) (2 * y.2 - y.1)
    apply max_le
    · calc
        _ = a * (2 * x.1 - x.2) + b * (2 * y.1 - y.2) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · calc
        _ = a * (2 * x.2 - x.1) + b * (2 * y.2 - y.1) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  · have hdiag (r : ℝ) : max (2 * r - r) (2 * r - r) = r := by
      rw [max_self]
      ring
    intro t ht ht'
    refine ⟨?_, ?_, ?_⟩
    · intro u hu hne
      change max (2 * t - t) (2 * t - t) < max (2 * u - t) (2 * t - u)
      rw [hdiag]
      rcases lt_or_gt_of_ne hne with h | h
      · exact lt_of_lt_of_le (by linarith) (le_max_right (2 * u - t) (2 * t - u))
      · exact lt_of_lt_of_le (by linarith) (le_max_left (2 * u - t) (2 * t - u))
    · intro v hv hne
      change max (2 * t - t) (2 * t - t) < max (2 * t - v) (2 * v - t)
      rw [hdiag]
      rcases lt_or_gt_of_ne hne with h | h
      · exact lt_of_lt_of_le (by linarith) (le_max_left (2 * t - v) (2 * v - t))
      · exact lt_of_lt_of_le (by linarith) (le_max_right (2 * t - v) (2 * v - t))
    · change max (2 * 0 - 0) (2 * 0 - 0) < max (2 * t - t) (2 * t - t)
      simpa only [hdiag] using ht
