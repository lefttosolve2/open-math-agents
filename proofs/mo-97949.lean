import OMAStatements.S_mo_97949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  refine ⟨![u 1, v 0], ⟨⟨![u 0, u 1, v 0], rfl, rfl, rfl, rfl⟩, ⟨![u 1, v 0, v 1], rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rintro w ⟨⟨t, h0, h1, h2, h3⟩, ⟨s, g0, g1, g2, g3⟩⟩
  ext i
  fin_cases i
  · simp; first | exact (h2.symm.trans h1) | exact (h2.symm.trans h1).symm
  · simp; first | exact (g1.symm.trans g2) | exact (g1.symm.trans g2).symm
