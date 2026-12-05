import OMAStatements.S_arxiv_2505_09535
import Mathlib

open OMA.S_arxiv_2505_09535 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V _ _ B hB z
  have h := hB z.2 z.1
  apply Complex.ext
  · simp [hyperbolicPairing, tubeLift, conjugate, complexPairing]
    ring
  · simp [hyperbolicPairing, tubeLift, conjugate, complexPairing]
    linarith
