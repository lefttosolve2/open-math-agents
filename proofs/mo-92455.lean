import OMAStatements.S_mo_92455

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  let e : C(Set.Icc (0 : ℝ) 1, X × Y) ≃
      (C(Set.Icc (0 : ℝ) 1, X) × C(Set.Icc (0 : ℝ) 1, Y)) :=
    { toFun := fun p => (⟨fun t => (p t).1, continuous_fst.comp p.continuous⟩,
        ⟨fun t => (p t).2, continuous_snd.comp p.continuous⟩)
      invFun := fun p => ⟨fun x => (p.1 x, p.2 x), p.1.continuous.prodMk p.2.continuous⟩
      left_inv := fun p => by ext t <;> rfl
      right_inv := fun p => by ext t <;> rfl }
  exact ⟨e, fun p t => rfl⟩
