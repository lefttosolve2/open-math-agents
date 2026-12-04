import OMAStatements.S_mo_139639

-- Proof against a statement another account has sent (pull request 154533); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139639.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac l u
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hA : (a - c) * x < b₃ - b₂ := by nlinarith
    have hB : b₄ - b₁ < (a - c) * x := by nlinarith
    have hrange : min l u < x ∧ (x : ℝ) < max l u := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hac) with hneg | hpos
      · have hxl : (x : ℝ) < l := by
          show (x : ℝ) < (b₄ - b₁) / (a - c)
          rw [lt_div_iff_of_neg hneg]; linarith
        have hxu : u < x := by
          show (b₃ - b₂) / (a - c) < x
          rw [div_lt_iff_of_neg hneg]; linarith
        exact ⟨lt_of_le_of_lt (min_le_right l u) hxu, lt_of_lt_of_le hxl (le_max_left l u)⟩
      · have hxl : l < x := by
          show (b₄ - b₁) / (a - c) < x
          rw [div_lt_iff₀ hpos]; linarith
        have hxu : (x : ℝ) < u := by
          show (x : ℝ) < (b₃ - b₂) / (a - c)
          rw [lt_div_iff₀ hpos]; linarith
        exact ⟨lt_of_le_of_lt (min_le_left l u) hxl, lt_of_lt_of_le hxu (le_max_right l u)⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · have := Int.floor_lt.mpr hrange.1
        omega
      · have := Int.lt_ceil.mpr hrange.2
        omega
    · have hy1 : max (a * x + b₂) (c * x + b₄) < y := max_lt h2 h4
      have hfl : ⌊max (a * x + b₂) (c * x + b₄)⌋ < y := Int.floor_lt.mpr hy1
      have hle : ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 ≤ y := hfl
      have : ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ y := by exact_mod_cast hle
      exact lt_of_le_of_lt this (lt_min h1 h3)
  · rintro ⟨x, _, hx⟩
    refine ⟨x, ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1, ?_, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le hx (min_le_left _ _)
    · have := Int.lt_floor_add_one (max (a * x + b₂) (c * x + b₄))
      push_cast
      exact lt_of_le_of_lt (le_max_left _ _) this
    · exact lt_of_lt_of_le hx (min_le_right _ _)
    · have := Int.lt_floor_add_one (max (a * x + b₂) (c * x + b₄))
      push_cast
      exact lt_of_le_of_lt (le_max_right _ _) this
