import OMAStatements.S_mo_415945
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

open NumberField NumberField.InfinitePlace

theorem OMA.solution : type_of% @OMA.S_mo_415945.main := by
  intro L _ _ _ h
  constructor
  intro w
  by_contra hw
  have hQ : (w.comap (algebraMap ℚ L)).IsReal := IsTotallyReal.isReal _
  have hu : ¬ IsUnramified ℚ w := fun hu =>
    (not_isComplex_iff_isReal.mpr hQ) ((isUnramified_iff.mp hu).resolve_left hw)
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm⟩ := even_nat_card_aut_of_not_isUnramified hu
  omega
