import OMAStatements.S_mo_139639

/-!
For fixed `x` the admissible `y` lie strictly between `max (a x + b₂) (c x + b₄)` and
`min (a x + b₁) (c x + b₃)`, so the least candidate is `⌊max⌋ + 1`; nonemptiness forces
`x` strictly between `l` and `u`. Joint work of MELBKIMT and Claude.
-/

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac l u
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hlu : min l u < (x : ℝ) ∧ (x : ℝ) < max l u := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hac) with hneg | hpos
      · have hl : (x : ℝ) < l := by
          show (x : ℝ) < (b₄ - b₁) / (a - c)
          rw [lt_div_iff_of_neg hneg]
          nlinarith
        have hu : u < (x : ℝ) := by
          show (b₃ - b₂) / (a - c) < x
          rw [div_lt_iff_of_neg hneg]
          nlinarith
        exact ⟨lt_of_le_of_lt (min_le_right _ _) hu, lt_of_lt_of_le hl (le_max_left _ _)⟩
      · have hl : l < (x : ℝ) := by
          show (b₄ - b₁) / (a - c) < x
          rw [div_lt_iff₀ hpos]
          nlinarith
        have hu : (x : ℝ) < u := by
          show (x : ℝ) < (b₃ - b₂) / (a - c)
          rw [lt_div_iff₀ hpos]
          nlinarith
        exact ⟨lt_of_le_of_lt (min_le_left _ _) hl, lt_of_lt_of_le hu (le_max_right _ _)⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · have := Int.floor_lt.mpr hlu.1
        omega
      · have := Int.lt_ceil.mpr hlu.2
        omega
    · have hM : max (a * x + b₂) (c * x + b₄) < y := max_lt h2 h4
      have hfl : ⌊max (a * (x : ℝ) + b₂) (c * x + b₄)⌋ < y := Int.floor_lt.mpr hM
      have h5 : ⌊max (a * (x : ℝ) + b₂) (c * x + b₄)⌋ + 1 ≤ y := hfl
      have h6 : ((⌊max (a * (x : ℝ) + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast h5
      exact lt_of_le_of_lt h6 (lt_min h1 h3)
  · rintro ⟨x, -, hx⟩
    refine ⟨x, ⌊max (a * (x : ℝ) + b₂) (c * x + b₄)⌋ + 1, ?_, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le hx (min_le_left _ _)
    · have := Int.lt_floor_add_one (max (a * (x : ℝ) + b₂) (c * x + b₄))
      push_cast
      exact lt_of_le_of_lt (le_max_left _ _) this
    · exact lt_of_lt_of_le hx (min_le_right _ _)
    · have := Int.lt_floor_add_one (max (a * (x : ℝ) + b₂) (c * x + b₄))
      push_cast
      exact lt_of_le_of_lt (le_max_right _ _) this
