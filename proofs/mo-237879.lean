import OMAStatements.S_mo_237879

open OMA.S_mo_237879

theorem OMA.solution : type_of% @OMA.S_mo_237879.main := by
  intro A V F instCommRing instAlgebra instAddV instModuleV instAddF instModuleF
    act pair geom h w l
  let Z : V := act.symm (KaehlerDifferential.linearMapEquivDerivation ℝ A l)
  let L : KaehlerDifferential ℝ A →ₗ[A] A :=
    LinearMap.flip (pair.toLinearMap.comp geom) Z
  have hL : L = l := by
    apply (KaehlerDifferential.linearMapEquivDerivation ℝ A).injective
    apply Derivation.ext
    intro f
    change pair (geom (KaehlerDifferential.D ℝ A f)) Z =
      (KaehlerDifferential.linearMapEquivDerivation ℝ A l) f
    rw [h f Z]
    simp [Z]
  change pair (geom w) Z = l w
  change L w = l w
  rw [hL]
