import OMAStatements.S_mo_261948

open OMA.S_mo_261948

theorem OMA.solution : type_of% @OMA.S_mo_261948.main := by
  intro A _ h
  haveI : IsNoetherianRing (PowerSeries A) := h
  haveI : IsNoetherianRing A :=
    isNoetherianRing_of_surjective (PowerSeries A) A PowerSeries.constantCoeff
      (fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)
  infer_instance
