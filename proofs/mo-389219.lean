import OMAStatements.S_mo_389219

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  let e : (ℂ × ℂ) ≃ (ℂ × ℂ) :=
    { toFun := OMA.S_mo_389219.F
      invFun := fun p => (p.2, 5 * (p.2 ^ 2 - p.1 - 1))
      left_inv := by
        rintro ⟨a, b⟩
        apply Prod.ext <;> simp [OMA.S_mo_389219.F] <;> ring
      right_inv := by
        rintro ⟨a, b⟩
        apply Prod.ext <;> simp [OMA.S_mo_389219.F] <;> ring }
  intro n
  have hi : Function.Injective (OMA.S_mo_389219.F^[n]) :=
    (show Function.Injective OMA.S_mo_389219.F from e.injective).iterate n
  have hs : Function.Surjective (OMA.S_mo_389219.F^[n]) :=
    (show Function.Surjective OMA.S_mo_389219.F from e.surjective).iterate n
  obtain ⟨x, hx⟩ := hs (0, 0)
  exact ⟨x, hx, fun y hy => hi (hy.trans hx.symm)⟩
