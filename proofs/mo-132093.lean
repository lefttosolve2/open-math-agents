import OMAStatements.S_mo_132093
import Mathlib

/-! The Segre relation is a polynomial identity. A linear relation between the four products,
evaluated at the four points with one `x` and one `y` coordinate equal to `1` and the others `0`,
gives the vanishing of each coefficient. -/

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  refine ⟨fun x0 x1 y0 y1 => by ring, ?_⟩
  intro a b c d h
  have h1 := h 1 0 1 0
  have h2 := h 1 0 0 1
  have h3 := h 0 1 1 0
  have h4 := h 0 1 0 1
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3,
    by linear_combination h4⟩
