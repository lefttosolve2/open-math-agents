import OMAStatements.S_mo_261948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_261948.main := by
  intro A _ h
  have : IsNoetherianRing A :=
    isNoetherianRing_of_surjective (PowerSeries A) A (PowerSeries.constantCoeff (R := A))
      (fun a => ⟨PowerSeries.C a, by simp⟩)
  infer_instance
