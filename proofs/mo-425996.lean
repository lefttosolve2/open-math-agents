import OMAStatements.S_mo_425996
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  have : ∀ k, χ t * (χ k * f (k + t)) = χ (k + t) * f (k + t) := by
    intro k; rw [hχ]; ring
  simp_rw [this]
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun k => rfl)
