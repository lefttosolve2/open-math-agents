import OMAStatements.S_mo_158836

open OMA.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k _ hk x
  constructor
  · intro h
    have hx : Algebra.trace (ZMod p) (ZMod p) x = x := by
      simp
    simpa [hx] using h.1
  · intro hx
    subst x
    cases k with
    | zero => cases hk
    | succ k =>
        simp [pow_succ]
