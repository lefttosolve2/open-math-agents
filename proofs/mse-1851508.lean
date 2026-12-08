import OMAStatements.S_mse_1851508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1851508.main := by
  intro a y
  rw [← Finset.sum_sub_distrib]
  have e : ∀ i ∈ Finset.range y, a + (y : ℤ) + (i : ℤ) - (a + (i : ℤ)) = (y : ℤ) := fun i _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring
