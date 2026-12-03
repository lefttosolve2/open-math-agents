import OMAStatements.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h2 : ((2 : ZMod 4), (0 : ZMod 2)) = (1, 0) + (1, 0) := by decide
  rw [h2, map_add]
  have hne : f (1, 0) + f (1, 0) ≠ 0 := by
    rw [← map_add, ← h2]
    intro h
    have := f.injective (h.trans (map_zero f).symm)
    revert this; decide
  generalize f (1, 0) = v at hne ⊢
  revert v; decide
