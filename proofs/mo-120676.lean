import OMAStatements.S_mo_120676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_120676.main := by
  intro d p A ε hd hε hp hA
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (4 * ε / Real.pi) * A = ε * (4 / Real.pi * A) := by ring
  rw [h1]
  have h2 : ε * (4 / Real.pi * A) ≤ ε * d ^ 2 := mul_le_mul_of_nonneg_left hA hε
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hp)]
