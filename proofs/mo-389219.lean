import OMAStatements.S_mo_389219

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  let e : (ℂ × ℂ) ≃ (ℂ × ℂ) :=
    { toFun := OMA.S_mo_389219.F
      invFun := fun p => (p.2, 5 * (p.2 ^ 2 - 1 - p.1))
      left_inv := fun ⟨z, w⟩ => by
        dsimp [OMA.S_mo_389219.F]
        ext <;> ring
      right_inv := fun ⟨u, v⟩ => by
        dsimp [OMA.S_mo_389219.F]
        ext <;> ring }
  intro n
  change ∃! p : ℂ × ℂ, (e^[n]) p = (0, 0)
  exact (e.bijective.iterate n).existsUnique (0, 0)
