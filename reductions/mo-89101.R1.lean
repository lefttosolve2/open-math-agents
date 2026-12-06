import OMAStatements.S_mo_89101

-- Reduction mo-89101.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_89101_R1

open OMA.S_mo_89101

def H1 : Prop := ∀ (R : Type u) [Ring R] (I : Submodule R R), (∀ n, Module.Free R (term I n).carrier)

def H2 : Prop := ∀ (R : Type u) [Ring R] (I : Submodule R R), Function.Surjective I.mkQ

def H3 : Prop := ∀ (R : Type u) [Ring R] (I : Submodule R R), (d I 0).range = I.mkQ.ker

def H4 : Prop := ∀ (R : Type u) [Ring R] (I : Submodule R R), (∀ n, (d I (n + 1)).range = (d I n).ker)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_89101.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_89101_R1
