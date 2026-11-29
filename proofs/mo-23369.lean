import OMAStatements.S_mo_23369

theorem OMA.solution : type_of% @OMA.S_mo_23369.main := by
  intro X Y _ _ q hc hs ho I
  exact (IsOpenQuotientMap.piMap (A := fun _ : I => X) (B := fun _ : I => Y)
    (f := fun _ => q) (fun _ => ⟨hs, hc, ho⟩)).isQuotientMap
