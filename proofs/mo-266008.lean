import OMAStatements.S_mo_266008

-- Problem: mo-266008
-- Credit: @blackhusky777 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y h hY
  refine le_trans (Finset.prod_le_prod ?_ ?_) hY
  · intro p hp
    obtain ⟨hpp, h0, h1⟩ := h p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
    have hle : f p / (p : ℝ) ≤ f p := div_le_self h0 hp1
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    obtain ⟨hpp, h0, h1⟩ := h p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
    have hle : f p / (p : ℝ) ≤ f p := div_le_self h0 hp1
    have hpos : 0 < 1 - f p := by linarith
    exact inv_anti₀ hpos (by linarith)
