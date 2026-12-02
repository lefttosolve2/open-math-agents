import OMAStatements.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have hmap : f (2, 0) = 2 • f (1, 0) := by
    have h1 : ((2 : ZMod 4), (0 : ZMod 2)) = 2 • ((1 : ZMod 4), (0 : ZMod 2)) := by decide
    rw [h1, map_nsmul]
  have hne : f (2, 0) ≠ (0, 0) := by
    intro h0
    have hinj : ((2 : ZMod 4), (0 : ZMod 2)) = (0, 0) :=
      f.injective (h0.trans (map_zero f).symm)
    exact absurd hinj (by decide)
  have hcases : ∀ x : ZMod 4 × ZMod 2, 2 • x = (0, 0) ∨ 2 • x = (2, 0) := by decide
  rcases hcases (f (1, 0)) with h0 | h20
  · exfalso
    exact hne (hmap.trans h0)
  · exact hmap.trans h20
