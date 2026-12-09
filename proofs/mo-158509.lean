import OMAStatements.S_mo_158509
import Mathlib

open OMA.S_mo_158509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158509.main) := by
  rintro ⟨-, h⟩
  have hs : Function.Surjective (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) := by decide
  have := h _ hs
  simp [totalDistance, R, S₂,
    Fin.sum_univ_five, Matrix.cons_val] at this
  norm_num at this
