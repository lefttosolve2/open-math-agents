import OMAStatements.S_mo_365743

-- Reduction mo-365743.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_365743_R1

open OMA.S_mo_365743

def H1 : Prop := ∀ (n : ℕ) (z v w : EuclideanSpace ℂ (Fin (n+1))), z ≠ 0 →
  inner ℂ z (horizontal z v) = 0

def H2 : Prop := ∀ (n : ℕ) (z v w : EuclideanSpace ℂ (Fin (n+1))), (∀ c d e : ℂ, c ≠ 0 → fs (c • z) (c • v + d • z) (c • w + e • z) = fs z v w)

def H3 : Prop := ∀ (n : ℕ) (z v w : EuclideanSpace ℂ (Fin (n+1))), ((fs z v v).re > 0 ↔ ¬ ∃ a : ℂ, v = a • z)

def H4 : Prop := ∀ (n : ℕ) (z v w : EuclideanSpace ℂ (Fin (n+1))), (∀ U : EuclideanSpace ℂ (Fin (n+1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+1)), fs (U z) (U v) (U w) = fs z v w)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_365743.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_365743_R1
