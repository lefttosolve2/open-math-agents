import OMAStatements.S_mo_326694
import Mathlib

namespace OMA.Aux_mo326694
open OMA.S_mo_326694 InnerProductSpace

theorem inner_symm_eq (E : Type _) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : StrongDual ℝ E) (y : E) :
    inner ℝ ((energyRiesz E).symm φ) y = φ y := by
  unfold energyRiesz
  exact toDual_symm_apply (𝕜 := ℝ) (E := E)

end OMA.Aux_mo326694

open OMA.S_mo_326694 InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hd A
  have hinner : ∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y := by
    intro x y
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, inner_add_left]
    rw [OMA.Aux_mo326694.inner_symm_eq]
  refine ⟨?_, ?_, hinner, ?_⟩
  · have h := (energyRiesz E).symm.toContinuousLinearMap.hasFDerivAt.comp u hd
    have hA : (energyRiesz E).symm.toContinuousLinearMap.comp
        ((energyRiesz E).toContinuousLinearMap + B) = A := by
      ext v
      simp [A]
    rw [hA] at h
    exact h
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    show inner ℝ (A x) y = inner ℝ x (A y)
    rw [hinner, real_inner_comm (A y) x, hinner, real_inner_comm, hB]
  · intro F _ _ _ J M hJ
    ext x
    apply ext_inner_right ℝ
    intro y
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, inner_add_left]
    rw [OMA.Aux_mo326694.inner_symm_eq, hJ, ContinuousLinearMap.adjoint_inner_left]
