import OMAStatements.S_mo_175738

open OMA.S_mo_175738


theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have hx : f (2, 0) = 2 • f (1, 0) := by
    have h : f (2 • (1, 0) : ZMod 4 × ZMod 2) = 2 • f (1, 0) := map_nsmul f 2 (1, 0)
    simpa using h
  have hsecond : (f (2, 0)).2 = 0 := by
    rw [hx, Prod.smul_snd, nsmul_eq_mul]
    have h2 : (↑(2:ℕ) : ZMod 2) = 0 := by decide
    rw [h2]
    simp
  have hfirst : (f (2, 0)).1 = 0 ∨ (f (2, 0)).1 = 2 := by
    rw [hx, Prod.smul_fst, nsmul_eq_mul]
    norm_num
    generalize ha : (f (1, 0)).1 = a
    fin_cases a <;> decide
  have hmem : f (2, 0) = 0 ∨ f (2, 0) = (2, 0) := by
    rcases hfirst with h0 | h2
    · left
      ext <;> simp [h0, hsecond]
    · right
      ext <;> simp [h2, hsecond]
  rcases hmem with h0 | h2
  · exfalso
    have hinj : Function.Injective f := f.injective
    have hne : ((2 : ZMod 4), (0 : ZMod 2)) ≠ ((0 : ZMod 4), (0 : ZMod 2)) := by
      decide
    have heq : ((2 : ZMod 4), (0 : ZMod 2)) = ((0 : ZMod 4), (0 : ZMod 2)) := by
      refine hinj (a₁ := ((2 : ZMod 4), (0 : ZMod 2)))
        (a₂ := ((0 : ZMod 4), (0 : ZMod 2))) ?_
      change f (2, 0) = f 0
      rw [map_zero]
      exact h0
    exact hne heq
  · exact h2
