import OMAStatements.S_mo_326694

namespace OMA.X_mo_326694
open OMA.S_mo_326694

theorem hR {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : StrongDual ℝ E) (y : E) : inner ℝ ((energyRiesz E).symm φ) y = φ y := by
  exact InnerProductSpace.toDual_symm_apply

end OMA.X_mo_326694

open OMA.X_mo_326694 OMA.S_mo_326694 in
theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hd A
  have hA : ∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y := by
    intro x y
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, inner_add_left, hR]
  refine ⟨?_, ?_, hA, ?_⟩
  · have h := ((energyRiesz E).symm : StrongDual ℝ E →L[ℝ] E).hasFDerivAt.comp u hd
    have e2 : A = ((energyRiesz E).symm : StrongDual ℝ E →L[ℝ] E).comp
        ((energyRiesz E : E →L[ℝ] StrongDual ℝ E) + B) := by
      ext x; simp [A]
    rw [e2]
    exact h
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    show inner ℝ (A x) y = inner ℝ x (A y)
    rw [hA, real_inner_comm (A y) x, hA, real_inner_comm x y, hB]
  · intro F _ _ _ J M hJ
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [hA]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left, hJ]
