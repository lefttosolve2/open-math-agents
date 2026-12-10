import OMAStatements.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  refine le_trans (Finset.prod_le_prod ?_ ?_) hY
  · intro p hp
    obtain ⟨hpp, h0, h1⟩ := hS p hp
    have : f p / p ≤ f p := div_le_self h0 (by exact_mod_cast hpp.one_lt.le)
    exact inv_nonneg.2 (by linarith)
  · intro p hp
    obtain ⟨hpp, h0, h1⟩ := hS p hp
    have : f p / p ≤ f p := div_le_self h0 (by exact_mod_cast hpp.one_lt.le)
    exact inv_anti₀ (by linarith) (by linarith)
