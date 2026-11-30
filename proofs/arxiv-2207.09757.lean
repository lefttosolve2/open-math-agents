import OMAStatements.S_arxiv_2207_09757
import Mathlib

-- Counterexample: N = 1 (γ' = 3/2), i = 4 > 3, so j* = 2. The coefficients L_{4j}, j = 0..4,
-- are 1, -44, -594, -924, -231, and |L_{43}| = 924 > 594 = |L_{42}|. The paper's proof reverses
-- the inequality when it solves f ≤ 1 for the ratio f = |L_{i,j+1}| / |L_{ij}|.

open OMA.S_arxiv_2207_09757 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have := h 1 4 (by norm_num) 3 (by norm_num)
  have e : (4 - 1 + 1) / 2 = 2 := rfl
  rw [e] at this
  simp only [L, Finset.prod_range_succ, Finset.prod_range_zero] at this
  norm_num [Nat.choose] at this
