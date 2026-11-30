import FormalConjectures.Arxiv.«2602.05192».FirstProof4

-- SPDX-License-Identifier: Apache-2.0
-- Original proof by @daniel-inderos; previous shortenings by @nskath and @harshb16.
-- Previous shortening by @nskath.
-- Further simplification by @sepahta using Codex: discharge coefficient nonvanishing
-- from the degree hypotheses and use the standard factorial simplifier.
-- Reindex the lower terms by their exponents and split off the leading monomial.

open Arxiv.«2602.05192» Polynomial Finset

theorem OMA.solution : type_of% @Arxiv.«2602.05192».finiteAdditiveConvolution_degree := by
  intro n p q hp hq
  rw [finiteAdditiveConvolution, ← sum_range_reflect, sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  simp_all [-map_mul, -map_sum, Nat.sub_sub_self, smul_eq_C_mul,
    degree_add_eq_right_of_degree_lt, degree_sum_fin_lt,
    coeff_ne_zero_of_eq_degree]

