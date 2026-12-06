import OMAStatements.S_mo_139639

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac
  set l := (b₄ - b₁) / (a - c)
  set u := (b₃ - b₂) / (a - c)
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hlow : max (a * (x : ℝ) + b₂) (c * (x : ℝ) + b₄) < (y : ℝ) := max_lt h2 h4
    have hhigh : (y : ℝ) < min (a * (x : ℝ) + b₁) (c * (x : ℝ) + b₃) := lt_min h1 h3
    have hy_ge : ⌊max (a * (x : ℝ) + b₂) (c * (x : ℝ) + b₄)⌋ + 1 ≤ y :=
      Int.add_one_le_iff.mpr (Int.floor_lt.mpr hlow)
    have hord : ((⌊max (a * (x : ℝ) + b₂) (c * (x : ℝ) + b₄)⌋ + 1 : ℤ) : ℝ) <
        min (a * (x : ℝ) + b₁) (c * (x : ℝ) + b₃) :=
      lt_of_le_of_lt (by exact_mod_cast hy_ge) hhigh
    have hx_bounds : min l u < (x : ℝ) ∧ (x : ℝ) < max l u := by
      have h14 : b₄ - b₁ < (a - c) * (x : ℝ) := by linarith
      have h23 : (a - c) * (x : ℝ) < b₃ - b₂ := by linarith
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · have hneg : a - c < 0 := by linarith
        have hxl : (x : ℝ) < l := by
          dsimp [l]; rw [lt_div_iff_of_neg hneg]; linarith
        have hux : u < (x : ℝ) := by
          dsimp [u]; rw [div_lt_iff_of_neg hneg]; linarith
        exact ⟨lt_of_le_of_lt (min_le_right _ _) hux, lt_of_lt_of_le hxl (le_max_left _ _)⟩
      · have hpos : 0 < a - c := by linarith
        have hlx : l < (x : ℝ) := by
          dsimp [l]; rw [div_lt_iff₀ hpos]; linarith
        have hxu : (x : ℝ) < u := by
          dsimp [u]; rw [lt_div_iff₀ hpos]; linarith
        exact ⟨lt_of_le_of_lt (min_le_left _ _) hlx, lt_of_lt_of_le hxu (le_max_right _ _)⟩
    refine ⟨x, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hord⟩
    · exact Int.add_one_le_iff.mpr (Int.floor_lt.mpr hx_bounds.1)
    · exact Int.le_sub_one_of_lt (Int.lt_ceil.mpr hx_bounds.2)
  · rintro ⟨x, _, hord⟩
    set y : ℤ := ⌊max (a * (x : ℝ) + b₂) (c * (x : ℝ) + b₄)⌋ + 1
    have hlow : max (a * (x : ℝ) + b₂) (c * (x : ℝ) + b₄) < (y : ℝ) := by
      dsimp [y]; exact_mod_cast Int.lt_floor_add_one (max (a * (x : ℝ) + b₂) (c * (x : ℝ) + b₄))
    have hhigh : (y : ℝ) < min (a * (x : ℝ) + b₁) (c * (x : ℝ) + b₃) := hord
    exact ⟨x, y,
      lt_of_lt_of_le hhigh (min_le_left _ _),
      lt_of_le_of_lt (le_max_left _ _) hlow,
      lt_of_lt_of_le hhigh (min_le_right _ _),
      lt_of_le_of_lt (le_max_right _ _) hlow⟩
