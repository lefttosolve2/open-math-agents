import OMAStatements.S_mo_450773

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hL hR
  constructor
  · intro x hx
    have hbx : b x ≠ 0 := fun h => hx (b.injective (h.trans (map_zero b).symm))
    exact a.bijective.comp ((hL _ hbx).comp c.bijective)
  · intro y hy
    have hcy : c y ≠ 0 := fun h => hy (c.injective (h.trans (map_zero c).symm))
    exact a.bijective.comp ((hR _ hcy).comp b.bijective)
