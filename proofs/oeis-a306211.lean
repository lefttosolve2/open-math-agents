import OMAStatements.S_oeis_a306211
import Mathlib

open OMA.S_oeis_a306211

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a306211.main) := by
  intro ⟨h1, h2⟩
  obtain ⟨n, hn⟩ := h2 6 (by decide)
  exact absurd (h1 n 6 hn) (by decide)
