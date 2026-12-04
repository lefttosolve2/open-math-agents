import OMAStatements.S_mo_63910

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_63910.main := by
  intro R M _ _ _ _ _
  have dualFlat (N : Type _) [AddCommGroup N] [Module R N] [Module.Finite R N]
      [Flat R N] : Flat R (Dual R N) := by
    letI := Module.finitePresentation_of_finite R N
    letI := Flat.projective_of_finitePresentation (R := R) (M := N)
    infer_instance
  haveI : Module.Finite R (Dual R M) := IsNoetherian.finite R (M →ₗ[R] R)
  constructor
  · intro h
    exact dualFlat (Dual R M)
  · intro h
    haveI : Module.Finite R (Dual R (Dual R M)) :=
      IsNoetherian.finite R (Dual R M →ₗ[R] R)
    letI := dualFlat (Dual R (Dual R M))
    exact Flat.of_retract (Dual.eval R (Dual R M)) (Dual.eval R M).dualMap rfl
