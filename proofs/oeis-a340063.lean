import OMAStatements.S_oeis_a340063
import Mathlib

-- The definition forces a 1 = 1, so 1 lies in the range of a, but 1 is not in Set.Ioi 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340063.main) := by
  rintro ⟨a, hA, -, hr⟩
  have h1 : a 1 = 1 := hA.2.2.1
  have hmem : a 1 ∈ Set.range a := ⟨1, rfl⟩
  rw [hr, h1] at hmem
  exact lt_irrefl 1 hmem
