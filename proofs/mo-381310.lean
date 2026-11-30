import OMAStatements.S_mo_381310
import Mathlib

open OMA.S_mo_381310 in
theorem OMA.solution : type_of% @OMA.S_mo_381310.main := by
  intro f g
  ext x
  change detector (f x) (g x) = 0 ↔ f x = 0 ∧ g x = 0
  simp only [detector, Complex.ofReal_eq_zero,
    add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    Complex.normSq_eq_zero]
