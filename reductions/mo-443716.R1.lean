import OMAStatements.S_mo_443716

-- Reduction mo-443716.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_443716_R1

open OMA.S_mo_443716

def H1 : Prop := (∀ m (A : Matrix (Fin m) (Fin 0) ℂ), ∃ z, A *ᵥ z = 0 ∧ ∀ i, ‖z i‖ = 1)

def H2 : Prop := ∀ m n (A : Matrix (Fin m) (Fin (n+1)) ℂ),
      (∃ t, IsLeast (cost A '' box n) t)

def H3 : Prop := ((∃ z, A *ᵥ z = 0 ∧ ∀ i, ‖z i‖ = 1) ↔ IsLeast (cost A '' box n) 0)

def H4 : Prop := (∀ p ∈ box n, cost A p = 0 → A *ᵥ vector p = 0 ∧ ∀ i, ‖vector p i‖ = 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_443716.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_443716_R1
