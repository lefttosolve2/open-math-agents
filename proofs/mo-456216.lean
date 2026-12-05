import OMAStatements.S_mo_456216
import Mathlib

open OMA.S_mo_456216
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X inst f g h
  constructor
  · simp [iterateDist]
  constructor
  · simp only [iterateDist, edist_comm]
  constructor
  · unfold iterateDist
    refine iSup_le fun x => iSup_le fun n => ?_
    exact (edist_triangle ((f^[n]) x) ((g^[n]) x) ((h^[n]) x)).trans
      (add_le_add (le_iSup_of_le x (le_iSup (fun n => edist ((f^[n]) x) ((g^[n]) x)) n))
        (le_iSup_of_le x (le_iSup (fun n => edist ((g^[n]) x) ((h^[n]) x)) n)))
  · constructor
    · intro hz
      funext x
      have hb : edist (f x) (g x) ≤ iterateDist f g := by
        simpa [iterateDist] using
          (le_iSup_of_le x (le_iSup (fun n : ℕ => edist ((f^[n]) x) ((g^[n]) x)) 1))
      rw [hz] at hb
      exact edist_eq_zero.mp (le_antisymm hb bot_le)
    · rintro rfl
      simp [iterateDist]