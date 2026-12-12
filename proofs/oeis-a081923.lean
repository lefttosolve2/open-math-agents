import OMAStatements.S_oeis_a081923

-- The summands and Pascal shift are from the upstream proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a081923.lean
-- Combine both shifts in a single identity so that only the k=0 boundary remains.
open Finset OMA.S_oeis_a081923

theorem OMA.solution : type_of% @OMA.S_oeis_a081923.main := by
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let F (i k : ℕ) := i.choose k * 2^(i-k) * (k+1).factorial
  have E (i : ℕ) : ∑ k ∈ range (i+1), F i k = a i := rfl
  have B (i : ℕ) : (∑ k ∈ range i, F i (k+1)) + 2^i = a i := by
    rw [← E, sum_range_succ']
    simp [F]
  have H : (∑ k ∈ range (n+2), (F (n+2) (k+1) + 2*(n+1)*F n k)) =
      ∑ k ∈ range (n+2), (2*F (n+1) (k+1) + (n+3)*F (n+1) k) := by
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    by_cases h : k ≤ n
    · have C : (n+1)*n.choose k + (k+2)*(n+1).choose k = (n+3)*(n+1).choose k := by
        rw [mul_comm _ (n.choose k), Nat.choose_mul_succ_eq, mul_comm _ (n+1-k),
          ← add_mul, show n+1-k+(k+2) = n+3 by omega]
      dsimp only [F]
      rw [Nat.choose_succ_succ' (n+1) k, show n+2-(k+1) = n+1-k by omega,
        show n+1-(k+1) = n-k by omega, show n+1-k = n-k+1 by omega,
        pow_succ, Nat.factorial_succ (k+1)]
      linarith only [congrArg (fun x => x * 2^(n-k) * (k+1).factorial) C]
    · obtain rfl : k = n+1 := by omega
      simp [F, Nat.factorial_succ]
  have Z (i : ℕ) : F i (i+1) = 0 := by simp [F]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_range_succ (F n), sum_range_succ (fun k => F (n+1) (k+1)),
    Z, Z, add_zero, add_zero, E, E] at H
  change a (n+2) + 2*(n+1)*a n = (n+5)*a (n+1)
  linarith only [H, B (n+1), B (n+2), pow_succ 2 (n+1)]
