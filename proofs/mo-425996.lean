import OMAStatements.S_mo_425996
import Mathlib

-- Reindex the sum by k -> k + t and use that chi is multiplicative.
theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight t) (fun k => χ k * f k)]
  apply Finset.sum_congr rfl
  intro k _
  show χ t * (χ k * f (k + t)) = χ (k + t) * f (k + t)
  rw [hχ]
  ring
