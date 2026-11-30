import OMAStatements.S_mo_245086

open OMA.S_mo_245086
open scoped BigOperators

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  let : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hinj
  let : Module.IsTorsionFree A (integralClosure A L) :=
    IsIntegralClosure.isTorsionFree A L
  let : Module.Free A (integralClosure A L) := inferInstance
  let : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) A⁰) L :=
    IsIntegralClosure.isLocalization A K L (integralClosure A L)
  let b := Module.Free.chooseBasis A (integralClosure A L)
  let bK := b.localizationLocalization K A⁰ L
  have hr : Module.finrank A (integralClosure A L) = Module.finrank K L := by
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis bK]
  exact ⟨hr ▸ Module.finBasis A (integralClosure A L)⟩
