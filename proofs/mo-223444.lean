import OMAStatements.S_mo_223444

/-!
Tower law for bases: `v.smulTower' u` is a `W`-basis of `U` indexed by `ι × κ` with
`(i, j)`-th member `v j • u i = algebraMap V U (v j) * u i`, and the image of `algebraMap` is
central, so this equals `u i * algebraMap V U (v j)`. Joint work of MELBKIMT and Claude.
-/

theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  exact ⟨v.smulTower' u, fun i j => by
    rw [Module.Basis.smulTower'_apply, Algebra.smul_def, Algebra.commutes]⟩
