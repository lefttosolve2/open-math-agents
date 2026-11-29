import OMAStatements.S_oeis_a232248

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a232248.main) := by
  intro h
  have hc := h 1 (by decide)
  have hn : ¬ ((OMA.S_oeis_a232248.expected 1).den = (OMA.S_oeis_a232248.proposed 1).den) := by decide +kernel
  exact hn hc