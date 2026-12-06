import OMAStatements.S_mo_443076

-- Reduction mo-443076.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_443076_R1

open OMA.S_mo_443076

def H1 : Prop := ∀ (X : Type*) [TopologicalSpace X], (graphTopology X ⊥ ≤ TopologicalSpace.vietoris X ↔ T1Space X)

def H2 : Prop := ∀ (X : Type*) [TopologicalSpace X], (TopologicalSpace.vietoris X ≤ graphTopology X ⊥ ↔ Finite X ∧ DiscreteTopology X)

def H3 : Prop := ∀ (X : Type*) [TopologicalSpace X], (graphTopology X sierpinski ≤ TopologicalSpace.vietoris X ↔ IsEmpty X)

def H4 : Prop := ∀ (X : Type*) [TopologicalSpace X], (TopologicalSpace.vietoris X ≤ graphTopology X sierpinski ↔
      Finite X ∧ DiscreteTopology X) ∧ (graphTopology X ⊤ ≤ TopologicalSpace.vietoris X ↔ IsEmpty X) ∧ TopologicalSpace.vietoris X ≤ graphTopology X ⊤

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_443076.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_443076_R1
