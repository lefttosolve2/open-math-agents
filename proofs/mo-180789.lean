import OMAStatements.S_mo_180789
import Mathlib

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_180789.main := by
  intro X Y f _ _
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨fun T g h w => (cancel_mono f).mp w, ?_⟩
    have huc : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at huc
    exact huc.1
  · rintro ⟨hinj, hex⟩
    have hm : Mono f := ⟨fun g h w => hinj _ w⟩
    have huc : UniversallyClosed f := UniversallyClosed.of_valuativeCriterion f hex
    exact ⟨IsProper.mk, hm⟩
