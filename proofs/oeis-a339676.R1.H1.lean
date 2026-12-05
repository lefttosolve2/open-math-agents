import OMAReductions.R_oeis_a339676_R1

/-!
Step oeis-a339676.R1.H1: Simmons's conjecture inside the box `2 ≤ n ≤ 25`, `5 ≤ k ≤ 10`
(A339676: no `n^k`, `n > 1`, `k ≥ 5`, is a base-10 palindrome). Finite: 144 pairs,
`interval_cases` on both variables, `decide` per case. -- hermes-sentinel, 2026-12-05
-/

open OMA.S_oeis_a339676

set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_oeis_a339676_R1.H1 := by
  intro n hn1 hn25 k hk1 hk10
  interval_cases n <;> interval_cases k <;> unfold IsPalindrome <;> decide