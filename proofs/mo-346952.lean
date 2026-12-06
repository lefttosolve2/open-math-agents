import OMAStatements.S_mo_346952
import Mathlib

open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  -- Empty is a valid 0-dimensional manifold with a trivial charted space
  haveI hChart : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty :=
    { atlas := ∅
      chartAt := fun x => Empty.elim x
      mem_chart_source := fun x => Empty.elim x
      chart_mem_atlas := fun x => Empty.elim x }
  haveI hMan : IsManifold (𝓡 0) ∞ Empty := by
    constructor
  -- Apply the statement to M = Empty
  have h0 := h 0 Empty
  obtain ⟨L, Γ, H, hbody⟩ := h0
  letI : Group L.carrier := L.group
  letI : TopologicalSpace L.carrier := L.topologicalSpace
  obtain ⟨_, _, hhomeo⟩ := hbody
  rcases hhomeo with ⟨e⟩
  -- A double coset space is always inhabited (contains Quotient.mk of 1),
  -- so there is an element of Empty, a contradiction.
  exact (e.symm (Quotient.mk (OMA.S_mo_346952.DoubleCosetSetoid Γ H) (1 : L.carrier))).elim
