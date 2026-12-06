import OMAStatements.S_mo_310901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp; omega
  · intro z; rw [Finset.mem_Icc, abs_le]; omega
