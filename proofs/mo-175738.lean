import OMAStatements.S_mo_175738

-- (2,0) = (1,0) + (1,0), so f (2,0) = y + y with y = f (1,0); every doubled element of
-- ℤ/4 × ℤ/2 is (0,0) or (2,0) (checked by `decide`), and f (2,0) ≠ 0 since f is injective.

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have hdbl : ∀ y : ZMod 4 × ZMod 2, y + y = (0, 0) ∨ y + y = (2, 0) := by decide
  have h2 : ((2, 0) : ZMod 4 × ZMod 2) = (1, 0) + (1, 0) := by decide
  have hne : f (2, 0) ≠ 0 := by
    intro h
    have : ((2, 0) : ZMod 4 × ZMod 2) = 0 := f.injective (by rw [h, map_zero])
    exact absurd this (by decide)
  have hf : f (2, 0) = f (1, 0) + f (1, 0) := by rw [← map_add, ← h2]
  rcases hdbl (f (1, 0)) with h | h
  · exact absurd (by rw [hf, h]; rfl) hne
  · rw [hf, h]
