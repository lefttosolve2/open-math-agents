import OMAStatements.S_mo_425996
import Mathlib

-- Pull χ t inside: χ t * χ k = χ (k + t); then reindex the sum by k -> k + t.

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  have h : ∀ k : A, χ t * (χ k * f (k + t)) = χ (k + t) * f (k + t) := by
    intro k
    rw [hχ k t]; ring
  simp_rw [h]
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun k => rfl)
