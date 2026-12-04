import OMAStatements.S_mo_423730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  have hD : ∀ x y : R, D (c * (D x * E y - E x * D y)) =
      c * (D (D x) * E y + D x * E (D y) - E (D x) * D y - E x * D (D y)) := by
    intro x y
    simp only [Derivation.leibniz, map_sub, smul_eq_mul, hcD, hcomm]
    ring
  have hE : ∀ x y : R, E (c * (D x * E y - E x * D y)) =
      c * (E (D x) * E y + D x * E (E y) - E (E x) * D y - E x * E (D y)) := by
    intro x y
    simp only [Derivation.leibniz, map_sub, smul_eq_mul, hcE, hcomm]
    ring
  simp only [OMA.S_mo_423730.bracket, hD, hE]
  ring
