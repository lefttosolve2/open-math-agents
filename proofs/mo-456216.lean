import OMAStatements.S_mo_456216
import Mathlib
open OMA.S_mo_456216 in
theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have le : ∀ (f g : X → X) x n, edist ((f^[n]) x) ((g^[n]) x) ≤ iterateDist f g :=
    fun f g x n => le_iSup_of_le x (le_iSup_of_le n le_rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [iterateDist]
  · unfold iterateDist
    simp only [edist_comm]
  · unfold iterateDist
    refine iSup_le fun x => iSup_le fun n => ?_
    exact (edist_triangle _ ((g^[n]) x) _).trans (add_le_add (le f g x n) (le g h x n))
  · constructor
    · intro H
      funext x
      have := le f g x 1
      rw [H] at this
      simpa using this
    · rintro rfl
      simp [iterateDist]
