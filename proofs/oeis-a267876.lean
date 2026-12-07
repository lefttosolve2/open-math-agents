import OMAStatements.S_oeis_a267876

-- Compute the fifth row of Rule 233 to refute the asserted recurrence.
open OMA.S_oeis_a267876 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267876.main) := by
  intro h
  exact (by decide +kernel : ¬ ((a 5 : ℤ) = 101 * a 4 - 100 * a 3)) (h.1 5 (by decide))
