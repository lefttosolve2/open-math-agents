import OMAStatements.S_mo_180789

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_180789.main := by
  intro X Y f _ _
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · rintro ⟨hproper, hmono⟩
    letI : Mono f := hmono
    refine ⟨fun T g h he => (cancel_mono f).mp he, ?_⟩
    rw [IsProper.eq_valuativeCriterion] at hproper
    exact hproper.1.1.1.existence
  · rintro ⟨hinj, hex⟩
    letI : Mono f := ⟨fun {_} {_} {_} h => hinj _ h⟩
    refine ⟨IsProper.of_valuativeCriterion f ?_, inferInstance⟩
    exact ValuativeCriterion.iff.mpr ⟨hex, IsSeparated.valuativeCriterion f⟩
