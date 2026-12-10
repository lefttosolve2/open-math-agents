import OMAStatements.S_mo_51819

theorem OMA.solution : type_of% @OMA.S_mo_51819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ r hr
    have hle : ∀ y z : L, y ≤ z := by
      intro y z
      have := (hr (r y z) y z).mpr le_rfl
      exact le_trans le_sup_right this
    exact ⟨fun y z => le_antisymm (hle y z) (hle z y)⟩
  · refine ⟨fun y z => y → z, ?_⟩
    intro x y z
    constructor
    · intro h hx hy
      exact h ⟨hx, hy⟩
    · intro h hxy
      exact h hxy.1 hxy.2
  · rintro ⟨r, hr⟩
    have := (hr (r 0 0 + 1) 0 0).mp (by simp)
    omega
