import OMAStatements.S_oeis_a138356

-- Problem: OEIS A138356, the binomial formula against the listed terms.
-- Upstream: statements/oeis-a138356.lean (declaration OMA.S_oeis_a138356.main)
-- Rewrite catalan as centralBinom / (n+1), then evaluate all 15 cases in the kernel.

theorem OMA.solution : type_of% @OMA.S_oeis_a138356.main := by
  simp only [OMA.S_oeis_a138356.c, catalan_eq_centralBinom_div, Nat.centralBinom]
  decide +kernel
