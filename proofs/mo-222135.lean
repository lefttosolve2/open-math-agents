import OMAStatements.S_mo_222135
import Mathlib

open OMA.S_mo_222135

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222135.main) := by
  intro h
  have h643 := h 6 4 3 (by omega) (by omega) (by omega) (by omega)
  let E : Finset (Fin 6 × Fin 4) :=
    {(0, 0), (1, 1), (2, 2), (3, 0), (3, 3), (4, 1), (4, 3), (5, 2), (5, 3)}
  have hcard : E.card = 9 := by decide
  have hnbhd : KNbhd 6 4 3 E := by unfold KNbhd; decide
  have hle : minEdges 6 4 3 ≤ 9 := Nat.sInf_le ⟨E, hnbhd, hcard⟩
  omega
