import OMAStatements.S_mo_5934

-- Reduction mo-5934.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_5934_R1

open OMA.S_mo_5934

def H1 : Prop := ∀ (n : ℕ) (S : Set (LinAut n)) (F : Set (Form n)), (S ⊆ stab F ↔ F ⊆ invForms S)

def H2 : Prop := ∀ (n : ℕ) (S : Set (LinAut n)) (F : Set (Form n)), invForms (Subgroup.closure S : Set (LinAut n)) = invForms S

def H3 : Prop := ∀ (n : ℕ) (S : Set (LinAut n)) (F : Set (Form n)), IsGreatest {H : Subgroup (LinAut n) | invForms H = invForms S} (stab (invForms S))

def H4 : Prop := ∀ (n : ℕ) (S : Set (LinAut n)) (F : Set (Form n)), IsGreatest {E : Set (Form n) | stab E = stab F} (invForms (stab F))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_5934.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_5934_R1
