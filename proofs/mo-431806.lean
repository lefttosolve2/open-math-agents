import OMAStatements.S_mo_431806

theorem OMA.solution : type_of% @OMA.S_mo_431806.main := by
  intro S _ f g m hm _ hcomm hgm ⟨x, hx⟩
  refine ⟨x, ?_⟩
  refine hx.mono ?_
  rintro y ⟨k, rfl⟩
  refine ⟨(m : ℤ) * k, ?_⟩
  dsimp only
  have h1 : (g * f) ^ ((m : ℤ) * k) = (f ^ m) ^ k := by
    rw [zpow_mul, hcomm.mul_zpow, zpow_natCast, hgm, one_mul]
    rw [zpow_natCast]
  rw [h1]
