import OMAStatements.S_mo_326694

open OMA.S_mo_326694

namespace OMA.P_mo_326694

open InnerProductSpace

lemma riesz_inner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : StrongDual ℝ E) (y : E) : inner ℝ ((energyRiesz E).symm φ) y = φ y := by
  show inner ℝ ((toDual ℝ E).symm φ) y = φ y
  exact toDual_symm_apply

end OMA.P_mo_326694

theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hf
  intro A
  have hA : ∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y := by
    intro x y
    show inner ℝ (x + (energyRiesz E).symm (B x)) y = _
    rw [inner_add_left, OMA.P_mo_326694.riesz_inner]
  refine ⟨?_, ?_, hA, ?_⟩
  · have h := ((energyRiesz E).symm.toContinuousLinearMap.hasFDerivAt
      (x := fderiv ℝ f u)).comp u hf
    have hEq : (energyRiesz E).symm.toContinuousLinearMap.comp
        ((energyRiesz E).toContinuousLinearMap + B) = A := by
      ext x
      simp [A]
    rw [hEq] at h
    exact h
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    show inner ℝ (A x) y = inner ℝ x (A y)
    rw [hA, real_inner_comm (A y) x, hA, hB x y, real_inner_comm x y]
  · intro F _ _ _ J M hJM
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [hA]
    show _ = inner ℝ (x + (ContinuousLinearMap.adjoint J) (M (J x))) y
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, hJM]
