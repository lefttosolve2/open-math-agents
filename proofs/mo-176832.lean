import OMAStatements.S_mo_176832
import Mathlib
open OMA.S_mo_176832
theorem OMA.solution : type_of% @OMA.S_mo_176832.main := by
  rintro ⟨P, hP, hinv⟩
  have hc : coord 1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Pol F)).2 (MvPolynomial.X_ne_zero _)
  have he : P (coord 0 / coord 1 + 1) = P (coord 0 / coord 1) := by
    simpa [moved, coord, add_div, div_self hc] using hinv (.X 0) (.X 1) hc (by simp [moved, coord])
  rw [map_add, hP] at he
  linarith
