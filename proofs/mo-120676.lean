import OMAStatements.S_mo_120676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_120676.main := by
  intro d p A ε hd hε hp hA
  have hA' : ε * (4 / Real.pi * A) ≤ ε * d ^ 2 :=
    mul_le_mul_of_nonneg_left hA hε
  have hinner : ε * d ≤ p - (2 - ε) * d := by
    nlinarith [hp]
  have hP : d * (ε * d) ≤ d * (p - (2 - ε) * d) :=
    mul_le_mul_of_nonneg_left hinner hd
  calc
    (4 * ε / Real.pi) * A = ε * (4 / Real.pi * A) := by ring
    _ ≤ ε * d ^ 2 := hA'
    _ = d * (ε * d) := by ring
    _ ≤ d * (p - (2 - ε) * d) := hP
