import OMAStatements.S_mo_374500

-- Reduction mo-374500.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_374500_R1

open OMA.S_mo_374500

def H1 : Prop := IsClosed L

def H2 : Prop := IsClosed R

def H3 : Prop := ∀ (B D : Type) [AddCommGroup B] [AddCommGroup D]
      (δ : H0 (L ∪ R) →+ D) (f : H0 (L ∪ R) →+ B) (g : B →+ D),
      Function.Exact mvSum δ → Function.Exact f g →
      g.comp f = 0

def H4 : Prop := δ ≠ g.comp f

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_374500.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_374500_R1
