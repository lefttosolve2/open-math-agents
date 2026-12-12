import OMAStatements.S_mo_191593
import Mathlib

/-- An explicit Latin square of order 10 (found by computer search). -/
def OMA.L191593 : Fin 10 → Fin 10 → Fin 10 :=
  ![![5, 8, 4, 1, 2, 0, 3, 9, 6, 7], ![2, 3, 1, 6, 8, 5, 7, 4, 9, 0], ![3, 4, 0, 9, 5, 1, 2, 7, 8, 6], ![9, 0, 8, 5, 4, 2, 6, 1, 7, 3], ![6, 2, 7, 4, 1, 3, 8, 5, 0, 9], ![1, 9, 6, 2, 3, 7, 4, 0, 5, 8], ![8, 1, 2, 7, 9, 4, 0, 6, 3, 5], ![0, 6, 9, 3, 7, 8, 5, 2, 4, 1], ![4, 7, 5, 8, 0, 6, 9, 3, 1, 2], ![7, 5, 3, 0, 6, 9, 1, 8, 2, 4]]

/-- An orthogonal mate of `OMA.L191593`, built from ten disjoint transversals. -/
def OMA.M191593 : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![6, 2, 9, 5, 7, 4, 8, 0, 3, 1], ![3, 5, 8, 4, 2, 7, 0, 1, 9, 6], ![2, 7, 6, 8, 9, 3, 1, 4, 5, 0], ![4, 8, 3, 7, 1, 9, 2, 6, 0, 5], ![8, 6, 7, 9, 5, 0, 3, 2, 1, 4], ![5, 0, 1, 2, 8, 6, 4, 9, 7, 3], ![9, 3, 0, 1, 6, 8, 7, 5, 4, 2], ![1, 4, 5, 0, 3, 2, 9, 8, 6, 7], ![7, 9, 4, 6, 0, 1, 5, 3, 2, 8]]

theorem OMA.solution : type_of% @OMA.S_mo_191593.main := by
  refine ⟨OMA.L191593, OMA.M191593, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_191593.IsLatin
    decide +kernel
  · unfold OMA.S_mo_191593.IsLatin
    decide +kernel
  · unfold OMA.S_mo_191593.Orthogonal
    decide +kernel
