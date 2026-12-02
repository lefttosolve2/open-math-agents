import OMAStatements.S_mo_158509
import Mathlib

/-!
Disproof: the assignment `{1,2},{3,4},{5}` (0-indexed `![0,0,1,1,2]`) is feasible and has
total distance `0.5657 + 0.7899 = 1.3556 < 2.2041`, the total of the claimed optimum `S₂`.
-/

open OMA.S_mo_158509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158509.main) := by
  rintro ⟨-, h⟩
  have hs : Function.Surjective (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) := by decide
  have h1 := h _ hs
  simp [totalDistance, Fin.sum_univ_succ, S₂, R, Fin.succ_lt_succ_iff] at h1
  norm_num at h1
