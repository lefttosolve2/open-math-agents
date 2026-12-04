import OMAStatements.S_arxiv_2002_05309

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05309.main := by
  intro E F _ _ _ _ X Y f μ lam _ _ hconv hconc xs x₀ x₁ u₀ u₁ ys y₀ y₁ v₀ v₁
    _ _ hx₀ hx₁ hy₀ hy₁ _ hu₁ _ hv₁ _ _ hmin₀ hmin₁ hmax₀ hmax₁
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have htotal : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hX := hconv y₁ hy₁
  have hY := hconc x₁ hx₁
  have hmidX := hX.1 hu₁ hx₀ hhalf hhalf htotal
  have hmidY := hY.1 hv₁ hy₀ hhalf hhalf htotal
  have hx := hX.2 hu₁ hx₀ hhalf hhalf htotal
  have hy := hY.2 hv₁ hy₀ hhalf hhalf htotal
  have h₁ := hmin₁ _ hmidX
  have h₂ := hmax₁ _ hmidY
  have h₃ := hmax₀ y₁ hy₁
  have h₄ := hmin₀ x₁ hx₁
  simp only [smul_eq_mul] at hx hy
  linarith only [hx, hy, h₁, h₂, h₃, h₄]
