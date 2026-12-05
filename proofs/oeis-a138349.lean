import OMAStatements.S_oeis_a138349

-- Problem: OEIS A138349: Moment sequence of tr(A) in USp(4).
-- Upstream: formal-conjectures statements/oeis-a138349.lean:0 (declaration OMA.S_oeis_a138349.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

open OMA.S_oeis_a138349

theorem OMA.solution : type_of% @OMA.S_oeis_a138349.main := by
  intro n
  refine ⟨?_, ?_⟩
  · unfold a
    rw [if_neg (by omega)]
  · unfold a
    rw [if_pos (by omega)]
    have h2 : 2 * n / 2 = n := by omega
    rw [h2, catalan_eq_centralBinom_div n, catalan_eq_centralBinom_div (n + 1),
      catalan_eq_centralBinom_div (n + 2)]
