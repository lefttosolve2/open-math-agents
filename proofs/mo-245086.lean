import OMAStatements.S_mo_245086
open OMA.S_mo_245086
open scoped BigOperators
namespace OMAAux_S_mo_245086

theorem main_aux :
    ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
      [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
      [Algebra A L] [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L]
      [Module.Finite A (integralClosure A L)],
      Nonempty (Module.Basis (Fin (Module.finrank K L)) A (integralClosure A L))  := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  have hi : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hi
  have : Module.IsTorsionFree A L := inferInstance
  have : Module.IsTorsionFree A (integralClosure A L) :=
    Subtype.val_injective.moduleIsTorsionFree _ (fun _ _ => rfl)
  have : Module.Free A (integralClosure A L) := Module.free_of_finite_type_torsion_free'
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have : Algebra.IsAlgebraic K L := inferInstance
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) (nonZeroDivisors A)) L :=
    IsIntegralClosure.isLocalization A K L (integralClosure A L)
  have hr : Module.finrank A (integralClosure A L) = Module.finrank K L := by
    have h1 : IsLocalizedModule (nonZeroDivisors A)
        (IsScalarTower.toAlgHom A (integralClosure A L) L).toLinearMap :=
      isLocalizedModule_iff_isLocalization.mpr inferInstance
    have h2 := IsLocalizedModule.isBaseChange (nonZeroDivisors A) K
      (IsScalarTower.toAlgHom A (integralClosure A L) L).toLinearMap
    have h3 := h2.equiv.finrank_eq
    rw [Module.finrank_baseChange] at h3
    exact h3
  exact ⟨Module.finBasisOfFinrankEq A (integralClosure A L) hr⟩
end OMAAux_S_mo_245086

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by exact @OMAAux_S_mo_245086.main_aux
