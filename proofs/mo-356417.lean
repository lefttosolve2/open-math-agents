import OMAStatements.S_mo_356417

-- Problem: injectivity threshold of subset products of n + i (MathOverflow 356417)
-- Proof: at n = 10806 the subsets {2, 417} and {30, 388} of {1, …, 421} have the same product,
-- since 10808 * 11223 = 10836 * 11194 = 28 * 29 * 386 * 387. So no n0 ≤ 10806 is a threshold.

open OMA.S_mo_356417 in
theorem OMA.solution : type_of% @OMA.S_mo_356417.main := by
  intro n0 h
  by_contra hn
  push Not at hn
  have := h 10806 hn {2, 417} {30, 388} (by decide) (by decide)
    (by simp [f])
  exact absurd this (by decide)
