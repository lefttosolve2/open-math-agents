import OMAStatements.S_mo_400809

open Set

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h₀ h₁
  have hdiff : OMA.S_mo_400809.A \ OMA.S_mo_400809.B t = Ioc t 1 ×ˢ Icc 0 1 := by
    ext ⟨x, y⟩
    simp only [OMA.S_mo_400809.A, OMA.S_mo_400809.B, mem_diff, mem_prod, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
      refine ⟨⟨?_, hx1⟩, hy0, hy1⟩
      by_contra hle
      exact hnot ⟨⟨hx0, le_of_not_gt hle⟩, hy0, hy1⟩
    · rintro ⟨⟨hxt, hx1⟩, hy0, hy1⟩
      refine ⟨⟨⟨by linarith, hx1⟩, hy0, hy1⟩, ?_⟩
      rintro ⟨⟨_, hxt'⟩, _⟩
      linarith
  have hcl : closure (Ioc t 1 ×ˢ Icc (0 : ℝ) 1) = Icc t 1 ×ˢ Icc 0 1 := by
    rw [closure_prod_eq, closure_Ioc h₁.ne, closure_Icc]
  have hint : interior (Ioc t 1 ×ˢ Icc (0 : ℝ) 1) = Ioo t 1 ×ˢ Ioo 0 1 := by
    rw [interior_prod_eq, interior_Ioc, interior_Icc]
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdiff, frontier, hcl, hint]
    refine ⟨⟨⟨le_rfl, h₁.le⟩, le_rfl, by norm_num⟩, ?_⟩
    rintro ⟨⟨ht, _⟩, _⟩
    linarith
  · rw [hdiff, frontier, hcl, hint]
    refine ⟨⟨⟨by linarith, by linarith⟩, le_rfl, by norm_num⟩, ?_⟩
    rintro ⟨⟨_, hlt⟩, _⟩
    linarith
  · rw [hdiff, frontier, hcl, hint]
    refine ⟨⟨⟨le_rfl, h₁.le⟩, by linarith, by linarith⟩, ?_⟩
    rintro ⟨⟨ht, _⟩, _⟩
    linarith
  · rw [hdiff, frontier, hcl, hint]
    refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
    rintro ⟨⟨_, hlt⟩, _⟩
    linarith
  · simp only [OMA.S_mo_400809.B, mem_prod, mem_Icc]
    rintro ⟨⟨_, hle⟩, _⟩
    linarith
