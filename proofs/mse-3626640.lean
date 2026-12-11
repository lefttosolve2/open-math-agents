import OMAStatements.S_mse_3626640
import Mathlib

/-!
# Proof of MSE 3626640: Five primitive Fermat–Catalan solutions

We verify positivity, pairwise coprimality of bases, the reciprocal exponent inequality
`n * k + m * k + m * n < m * n * k`, and the power equation `a ^ m + b ^ n = c ^ k`
for each of the five explicit solutions.
-/

theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold OMA.S_mse_3626640.IsSolution
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by norm_num, by norm_num⟩
