import OMAStatements.S_mo_326694

open OMA.S_mo_326694

theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hSymmetric hDerivative
  let A := ContinuousLinearMap.id ℝ E + (energyRiesz E).symm.toContinuousLinearMap.comp B
  have hComposition :
      (energyRiesz E).symm.toContinuousLinearMap.comp
        ((energyRiesz E).toContinuousLinearMap + B) = A := by
    apply ContinuousLinearMap.ext
    intro x
    change (energyRiesz E).symm (energyRiesz E x + B x) =
      x + (energyRiesz E).symm (B x)
    rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
  have hPairing (x y : E) : inner ℝ (A x) y = inner ℝ x y + B x y := by
    have hRiesz : inner ℝ ((energyRiesz E).symm (B x)) y = B x y :=
      InnerProductSpace.toDual_symm_apply
    change inner ℝ (x + (energyRiesz E).symm (B x)) y = inner ℝ x y + B x y
    rw [inner_add_left, hRiesz]
  refine ⟨?_, ?_, hPairing, ?_⟩
  · have h := (energyRiesz E).symm.toContinuousLinearMap.hasFDerivAt.comp u hDerivative
    rw [hComposition] at h
    exact h
  · change IsSelfAdjoint A
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change inner ℝ (A x) y = inner ℝ x (A y)
    rw [hPairing x y, real_inner_comm (A y) x, hPairing y x,
      real_inner_comm x y, hSymmetric x y]
  · intro F _ _ _ J M hRepresentation
    change A = _
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [hPairing x y, hRepresentation x y]
    change inner ℝ x y + inner ℝ (M (J x)) (J y) =
      inner ℝ (x + J.adjoint (M (J x))) y
    rw [inner_add_left, J.adjoint_inner_left]
