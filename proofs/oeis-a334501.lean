import OMAStatements.S_oeis_a334501

-- At index 11 the numerator still contributes -2 to the recurrence.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334501.main) := by
  intro h
  have e := h.1 11
  have := h.2 11 (by decide)
  simp [OMA.S_oeis_a334501.numerator] at e this
  omega
