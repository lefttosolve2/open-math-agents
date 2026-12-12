import OMAStatements.S_oeis_a082031

-- Use the descending factorial weight of @ivillar in the upstream proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a082031.lean
-- Combine both shifts in a single identity so that only the k=0 boundary remains.
open Finset OMA.S_oeis_a082031

theorem OMA.solution : type_of% @OMA.S_oeis_a082031.main := by
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let c (k : ℕ) := k.factorial * (k+2).choose 2
  have step (k : ℕ) : c (k+1) = (k+3)*c k := by
    have e : (k+2).choose 2 * (k+3) = (k+3).choose 2 * (k+1) := Nat.choose_mul_succ_eq (k+2) 2
    simp only [c, Nat.factorial_succ]
    linarith only [congrArg (k.factorial * ·) e]
  let F (i k : ℕ) := i.choose k * 2^(i-k) * c k
  let A (i : ℕ) := ∑ k ∈ range (i+1), F i k
  have castA (i : ℕ) : a i = (A i : ℤ) := by
    simp [a, A, F, c, mul_assoc, mul_comm, mul_left_comm]
  have E (i : ℕ) : ∑ k ∈ range (i+1), F i k = A i := rfl
  have B (i : ℕ) : (∑ k ∈ range i, F i (k+1)) + 2^i = A i := by
    rw [← E, sum_range_succ']
    simp [F, c]
  have H : (∑ k ∈ range (n+2), (F (n+2) (k+1) + 2*(n+1)*F n k)) =
      ∑ k ∈ range (n+2), (2*F (n+1) (k+1) + (n+4)*F (n+1) k) := by
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    by_cases h : k ≤ n
    · have C : (n+1)*n.choose k + (k+3)*(n+1).choose k = (n+4)*(n+1).choose k := by
        rw [mul_comm _ (n.choose k), Nat.choose_mul_succ_eq, mul_comm _ (n+1-k),
          ← add_mul, show n+1-k+(k+3) = n+4 by omega]
      dsimp only [F]
      rw [Nat.choose_succ_succ' (n+1) k, show n+2-(k+1) = n+1-k by omega,
        show n+1-(k+1) = n-k by omega, show n+1-k = n-k+1 by omega,
        pow_succ, step k]
      linarith only [congrArg (fun x => x * 2^(n-k) * c k) C]
    · obtain rfl : k = n+1 := by omega
      simp [F, step (n+1)]
  have Z (i : ℕ) : F i (i+1) = 0 := by simp [F]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_range_succ (F n), sum_range_succ (fun k => F (n+1) (k+1)),
    Z, Z, add_zero, add_zero, E, E] at H
  rw [show n+2-1=n+1 by omega, show n+2-2=n by omega, castA, castA, castA]
  push_cast
  linarith only [H, B (n+1), B (n+2), pow_succ 2 (n+1)]
