import OMAStatements.S_mo_310901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  refine ⟨?_, fun z => ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]
    omega
  · rw [Finset.mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      constructor <;> omega
