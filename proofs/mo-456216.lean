import OMAStatements.S_mo_456216
import Mathlib

open OMA.S_mo_456216 in
-- The sup of pointwise extended distances along iterates is an extended metric on self-maps.
theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have hle : ∀ (f g : X → X) (x : X) (n : ℕ),
      edist ((f^[n]) x) ((g^[n]) x) ≤ iterateDist f g := by
    intro f g x n
    exact le_iSup_of_le x (le_iSup (fun n => edist ((f^[n]) x) ((g^[n]) x)) n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [iterateDist]
  · simp only [iterateDist, edist_comm]
  · apply iSup_le; intro x; apply iSup_le; intro n
    calc edist ((f^[n]) x) ((h^[n]) x)
        ≤ edist ((f^[n]) x) ((g^[n]) x) + edist ((g^[n]) x) ((h^[n]) x) := edist_triangle _ _ _
      _ ≤ iterateDist f g + iterateDist g h := add_le_add (hle f g x n) (hle g h x n)
  · constructor
    · intro h0
      funext x
      have := hle f g x 1
      rw [h0] at this
      simpa using this
    · rintro rfl
      simp [iterateDist]
