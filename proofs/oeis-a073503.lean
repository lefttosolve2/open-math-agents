import OMAStatements.S_oeis_a073503

open OMA.S_oeis_a073503

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073503.main) := by
  intro h
  have limit := h.2 49 (by decide)
  rw [a, show 49 - 1 = Nat.count qualifies 106 by decide +kernel,
    Nat.nth_count (by decide +kernel)] at limit
  norm_num at limit
