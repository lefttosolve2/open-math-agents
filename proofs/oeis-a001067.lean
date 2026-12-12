import OMAStatements.S_oeis_a001067

-- Bernoulli table and recurrence adapted from the upstream proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001067.lean

open OMA.S_oeis_a001067

private def bernoulliTable (n : ℕ) : ℚ :=
  ([1,1/2,1/6,0,-1/30,0,1/42,0,-1/30,0,5/66,0,-691/2730,0,7/6,0,
    -3617/510,0,43867/798,0,-174611/330] : List ℚ).getD n 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001067.main) := by
  have table : ∀ n : Fin 21, 1 - ∑ k ∈ Finset.range n.val,
      n.val.choose k / (n.val - k + 1) * bernoulliTable k = bernoulliTable n := by decide +kernel
  have bern (n : ℕ) (hn : n < 21) : bernoulli' n = bernoulliTable n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [bernoulli'_def]
      refine (congrArg (1 - ·) (Finset.sum_congr rfl ?_)).trans (table ⟨n, hn⟩)
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [ih k hk' (hk'.trans hn)]
  intro claim
  specialize claim 10 (by decide)
  rw [absNumerator, show (2 : ℕ) * 10 = 20 by decide,
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bern 20 (by decide)] at claim
  -- The numerator is 174611 = 283 * 617.
  rw [show (bernoulliTable 20 / (2 * ↑(10 : ℕ))).num.natAbs = 174611 by decide +kernel] at claim
  norm_num at claim
