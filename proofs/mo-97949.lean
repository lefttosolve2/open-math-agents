import OMAStatements.S_mo_97949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  refine ⟨![u 1, v 0], ⟨⟨![u 0, u 1, v 0], rfl, rfl, rfl, rfl⟩,
    ⟨![u 1, v 0, v 1], rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rintro w ⟨⟨t, h0, h1, h2, h3⟩, ⟨s, k0, k1, k2, k3⟩⟩
  have e0 : w 0 = u 1 := h2.symm.trans h1
  have e1 : w 1 = v 0 := k1.symm.trans k2
  funext i
  fin_cases i
  · exact e0
  · exact e1
