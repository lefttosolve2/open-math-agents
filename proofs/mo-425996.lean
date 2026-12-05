import OMAStatements.S_mo_425996
import Mathlib

open OMA.S_mo_425996

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A inst finite χ f hχ t
  rw [Finset.mul_sum]
  calc
    (∑ k, χ t * (χ k * f (k+t))) = ∑ k, χ (k+t) * f (k+t) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hχ]
      ring
    _ = ∑ k, χ k * f k := Equiv.sum_comp (Equiv.addRight t) (fun k => χ k * f k)