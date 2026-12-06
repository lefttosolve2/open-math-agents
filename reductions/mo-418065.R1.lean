import OMAStatements.S_mo_418065

-- Reduction mo-418065.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_418065_R1

open OMA.S_mo_418065

def H1 : Prop := ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G], actionKernel G 0 = ⊤

def H2 : Prop := ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G], Antitone (actionKernel G)

def H3 : Prop := ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G], (∀ n, (actionKernel G n).Normal ∧ (actionKernel G n).FiniteIndex)

def H4 : Prop := ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G], (⨅ n, actionKernel G n) = ⊥

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_418065.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_418065_R1
