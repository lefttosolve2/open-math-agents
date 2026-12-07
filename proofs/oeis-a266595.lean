import OMAStatements.S_oeis_a266595

-- Compute the fifth row of Rule 37 to refute the asserted recurrence.
open OMA.S_oeis_a266595 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266595.main) := by
  intro h
  exact (by decide +kernel : ¬ ((a 5 : ℤ) = 2 * a 3 - a 1)) (h.2.1 5 (by decide))
