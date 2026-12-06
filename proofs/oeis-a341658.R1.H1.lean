import OMAReductions.R_oeis_a341658_R1

theorem OMA.disproof : ¬ (OMA.R_oeis_a341658_R1.H1) := by
  intro h
  have count : (13 ^ 2 - 1 : ℕ).divisors.card = 16 := by decide
  have claimed := h.2.1
  omega
