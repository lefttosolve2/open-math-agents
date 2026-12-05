import OMAStatements.S_mo_83084
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hbc
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hx : 0 < Real.sqrt a * Real.sqrt c := mul_pos hsa hsc
  have hsq : (Real.sqrt a * Real.sqrt c) ^ 2 = a * c := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hc)]
  have hb : b ^ 2 ≤ (Real.sqrt a * Real.sqrt c) ^ 2 := by
    rw [hsq]
    exact hbc
  have hlow : -(Real.sqrt a * Real.sqrt c) ≤ b := by
    nlinarith
  have hupp : b ≤ Real.sqrt a * Real.sqrt c := by
    nlinarith
  constructor
  · rw [abs_le]
    constructor
    · apply (le_div_iff₀ hx).2
      nlinarith
    · apply (div_le_iff₀ hx).2
      field_simp
      assumption
  · have hdiv : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
      field_simp
      linarith
    nlinarith
