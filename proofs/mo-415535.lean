import OMAStatements.S_mo_415535

open OMA.S_mo_415535

theorem OMA.solution : type_of% @OMA.S_mo_415535.main := by
  intro Cell arrow known data
  constructor
  · rintro ⟨field, hknown, harrow⟩
    have hfield : ∀ x y, Relation.EqvGen arrow x y → field x = field y := by
      intro x y hxy
      induction hxy
      case rel =>
        exact (sub_eq_zero.mp (harrow _ _ (by assumption))).symm
      case refl =>
        rfl
      case symm =>
        exact Eq.symm (by assumption)
      case trans =>
        exact Eq.trans (by assumption) (by assumption)
    intro x y hx hy hxy
    exact (hknown x hx).symm.trans ((hfield x y hxy).trans (hknown y hy))
  · intro hdata
    classical
    let hasKnown := fun x => ∃ z, z ∈ known ∧ Relation.EqvGen arrow z x
    let field : Cell → ℝ := fun x =>
      if h : hasKnown x then data (Classical.choose h) else 0
    refine ⟨field, ?_, ?_⟩
    · intro x hx
      have h : hasKnown x := ⟨x, hx, by apply Relation.EqvGen.refl⟩
      simp only [field, dif_pos h]
      exact hdata _ _ (Classical.choose_spec h).1 hx (Classical.choose_spec h).2
    · intro x y hxy
      apply sub_eq_zero.mpr
      have hstep : Relation.EqvGen arrow x y := by
        apply Relation.EqvGen.rel
        exact hxy
      have hback : Relation.EqvGen arrow y x := by
        apply Relation.EqvGen.symm
        exact hstep
      by_cases hx : hasKnown x
      · have hy : hasKnown y := by
          obtain ⟨z, hz, hzx⟩ := hx
          refine ⟨z, hz, ?_⟩
          apply Relation.EqvGen.trans
          · exact hzx
          · exact hstep
        simp only [field, dif_pos hx, dif_pos hy]
        apply hdata _ _ (Classical.choose_spec hy).1 (Classical.choose_spec hx).1
        apply Relation.EqvGen.trans
        · exact (Classical.choose_spec hy).2
        · apply Relation.EqvGen.trans
          · exact hback
          · apply Relation.EqvGen.symm
            exact (Classical.choose_spec hx).2
      · have hy : ¬ hasKnown y := by
          rintro ⟨z, hz, hzy⟩
          apply hx
          refine ⟨z, hz, ?_⟩
          apply Relation.EqvGen.trans
          · exact hzy
          · exact hback
        simp only [field, dif_neg hx, dif_neg hy]
