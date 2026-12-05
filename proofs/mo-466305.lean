import OMAStatements.S_mo_466305
open OMA.S_mo_466305
namespace OMAAux_S_mo_466305

theorem main_aux : ∀ x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : ℂ,
    (∀ t : ℂ, x₁*(t-y₁)*(t-y₂) + x₂*(t-z₁)*(t-z₂) = (t-w₁)*(t-w₂)) ↔
    x₁+x₂ = 1 ∧ x₁*(y₁+y₂)+x₂*(z₁+z₂) = w₁+w₂ ∧
      x₁*y₁*y₂+x₂*z₁*z₂ = w₁*w₂  := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (h1 + h2) / 2 - h0
    · linear_combination (h2 - h1) / 2
    · linear_combination h0
  · rintro ⟨h1, h2, h3⟩ t
    linear_combination t ^ 2 * h1 - t * h2 + h3
end OMAAux_S_mo_466305

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by exact @OMAAux_S_mo_466305.main_aux
