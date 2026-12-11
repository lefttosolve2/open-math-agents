import OMAStatements.S_mo_258285

theorem OMA.solution : type_of% @OMA.S_mo_258285.main := fun A B C H K _ _ i d b hex eff f g hf hg h0 => by
  funext n
  induction n with
  | zero => exact funext h0
  | succ n ih =>
    funext X
    ext x
    obtain ⟨e, h, he⟩ := eff n X x
    subst X
    obtain ⟨y, rfl⟩ := (hex n e x).mp he
    rw [hf, hg, ih]
