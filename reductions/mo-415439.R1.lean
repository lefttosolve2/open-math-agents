import OMAStatements.S_mo_415439

-- Reduction mo-415439.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_415439_R1

open OMA.S_mo_415439

def H1 : Prop := PreservesFiniteLimits.{u}

def H2 : Prop := exponentialProperty.{u}

def H3 : Prop := NoSmallConservativeFamily.{u}

def H4 : Prop := ∀ X : TopCat.{u}, HasRank X

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_415439.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_415439_R1
