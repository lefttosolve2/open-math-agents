import OMAStatements.S_mo_456216

-- Reduction mo-456216.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_456216_R1

open OMA.S_mo_456216

def H1 : Prop := ∀ {X : Type*} [EMetricSpace X] (f g h : X → X), iterateDist f f = 0

def H2 : Prop := ∀ {X : Type*} [EMetricSpace X] (f g h : X → X), iterateDist f g = iterateDist g f

def H3 : Prop := ∀ {X : Type*} [EMetricSpace X] (f g h : X → X), iterateDist f h ≤ iterateDist f g + iterateDist g h

def H4 : Prop := ∀ {X : Type*} [EMetricSpace X] (f g h : X → X), (iterateDist f g = 0 ↔ f = g)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_456216.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_456216_R1
