import OMAStatements.S_mo_180789

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_180789.main := by
  intro X Y f _ _
  constructor
  · intro h
    refine ⟨fun T g h he => (cancel_mono f).mp he, ?_⟩
    have hc : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at hc
    exact hc.1
  · rintro ⟨hi, he⟩
    haveI : Mono f := ⟨fun {T} g h eq => hi T eq⟩
    have hp : IsProper f := IsProper.of_valuativeCriterion f
      (ValuativeCriterion.iff.mpr ⟨he, IsSeparated.valuativeCriterion f⟩)
    exact (IsClosedImmersion.iff_isProper_and_mono f).mpr ⟨hp, inferInstance⟩
