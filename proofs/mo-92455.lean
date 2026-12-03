import OMAStatements.S_mo_92455
open scoped ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  let e : C(Set.Icc (0 : ℝ) 1, X × Y) ≃
      (C(Set.Icc (0 : ℝ) 1, X) × C(Set.Icc (0 : ℝ) 1, Y)) :=
    { toFun := fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p)
      invFun := fun q => q.1.prodMk q.2
      left_inv := by intro p; ext t <;> rfl
      right_inv := by intro q; cases q; rfl }
  exact ⟨e, fun p t => rfl⟩