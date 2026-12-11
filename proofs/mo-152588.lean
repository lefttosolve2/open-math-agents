import OMAStatements.S_mo_152588
open WeierstrassCurve

/-! Whole problem `mo-152588`: for the curve `X_0(11) : y² + y = x³ - x² - 10x - 20` we have
`c₄ = 496`, `Δ = -161051`, the ratio `c₄³/Δ = -122023936/161051`, which is not an integer. -/

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_mo_152588.X0_11, c₄, b₂, b₄]; norm_num
  · simp only [OMA.S_mo_152588.X0_11, Δ, b₂, b₄, b₆, b₈]; norm_num
  · simp only [OMA.S_mo_152588.X0_11, c₄, b₂, b₄, Δ, b₆, b₈]; norm_num
  · rintro ⟨n, hn⟩
    simp only [OMA.S_mo_152588.X0_11, c₄, b₂, b₄, Δ, b₆, b₈] at hn
    have h : (n : ℚ) * 161051 = -122023936 := by
      rw [← hn]; norm_num
    have h' : (n * 161051 : ℤ) = -122023936 := by exact_mod_cast h
    omega