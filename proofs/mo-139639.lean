import OMAStatements.S_mo_139639

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac
  simp only []
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hmn : min ((b₄ - b₁) / (a - c)) ((b₃ - b₂) / (a - c)) < x ∧
        (x : ℝ) < max ((b₄ - b₁) / (a - c)) ((b₃ - b₂) / (a - c)) := by
      rcases lt_or_gt_of_ne hac with h | h
      · have hn : a - c < 0 := by linarith
        have e1 : (b₃ - b₂) / (a - c) < x := by
          rw [div_lt_iff_of_neg hn]; nlinarith
        have e2 : (x : ℝ) < (b₄ - b₁) / (a - c) := by
          rw [lt_div_iff_of_neg hn]; nlinarith
        exact ⟨lt_of_le_of_lt (min_le_right _ _) e1, lt_of_lt_of_le e2 (le_max_left _ _)⟩
      · have hn : 0 < a - c := by linarith
        have e1 : (b₄ - b₁) / (a - c) < x := by
          rw [div_lt_iff₀ hn]; nlinarith
        have e2 : (x : ℝ) < (b₃ - b₂) / (a - c) := by
          rw [lt_div_iff₀ hn]; nlinarith
        exact ⟨lt_of_le_of_lt (min_le_left _ _) e1, lt_of_lt_of_le e2 (le_max_right _ _)⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · have := Int.floor_lt.mpr hmn.1; omega
      · have := Int.lt_ceil.mpr hmn.2; omega
    · have hy : ⌊max (a * x + b₂) (c * x + b₄)⌋ < y :=
        Int.floor_lt.mpr (max_lt h2 h4)
      have hy' : ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 ≤ y := hy
      have : ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ y := by exact_mod_cast hy'
      exact lt_of_le_of_lt this (lt_min h1 h3)
  · rintro ⟨x, -, hx⟩
    refine ⟨x, ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1, ?_⟩
    have hl := Int.lt_floor_add_one (max (a * x + b₂) (c * x + b₄))
    push_cast at hx ⊢
    refine ⟨lt_of_lt_of_le hx (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hl,
      lt_of_lt_of_le hx (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hl⟩
