import OMAStatements.S_oeis_a354753

open OMA.S_oeis_a354753

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354753.main) := by
  intro h
  have h23 : term 2 = term 3 := by decide
  have heq := h.injOn (show 0 < (2 : ℕ) by decide) (show 0 < (3 : ℕ) by decide) h23
  omega
