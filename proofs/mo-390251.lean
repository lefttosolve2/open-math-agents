import OMAStatements.S_mo_390251
import Mathlib

/-!
Disproof of mo-390251. `f = X² - 1 = (X - 1)(X + 1)` is reducible, and `f + 1 = X · X` is not
irreducible.
Credit: @yhay81
-/

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have hred : OMA.S_mo_390251.ReduciblePoly ((X - 1) * (X + 1) : ℚ[X]) :=
    ⟨X - 1, X + 1, not_isUnit_X_sub_C 1, by
      have := not_isUnit_X_sub_C (R := ℚ) (-1)
      simpa using this, rfl⟩
  have hi := h _ hred
  have : ((X - 1) * (X + 1) + 1 : ℚ[X]) = X * X := by ring
  rw [this] at hi
  rcases hi.isUnit_or_isUnit rfl with hu | hu <;> exact not_isUnit_X hu
