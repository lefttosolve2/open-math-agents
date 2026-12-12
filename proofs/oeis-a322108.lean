import OMAStatements.S_oeis_a322108

/-!
Use the paired-sum formula from the previous proof, then evaluate both
triangular indices on each residue class of n - 1 modulo four.
Source: https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a322108.lean (via LTS Wiki)
-/
open OMA.S_oeis_a322108 in
theorem OMA.solution : type_of% @OMA.S_oeis_a322108.main := by
  intro n hn
  have c (m : ℕ) : 4 * cumulative m = m * (m + 2) + m % 2 := by
    induction m using Nat.twoStepInduction <;>
      simp [cumulative, Finset.sum_range_succ] at * <;> ring_nf at * <;> omega
  obtain ⟨k,r,hr,rfl⟩ : ∃ k r : ℕ, r < 4 ∧ n = 4*k+r+1 :=
    ⟨(n-1)/4, (n-1)%4, by omega, by omega⟩
  have t (j : ℕ) : steps (4*k+j) = 8*k^2 + 4*k*j + 2*k + j*(j+1)/2 := by
    unfold steps
    ring_nf
    omega
  simp only [distance, Nat.add_sub_cancel]
  simp only [add_assoc (4*k), t]
  have a := c (8*k^2 + 4*k*(r+1) + 2*k + (r+1)*(r+1+1)/2)
  have b := c (8*k^2 + 4*k*r + 2*k + r*(r+1)/2 + 1)
  interval_cases r <;> simp [correction] <;> zify at a b ⊢ <;> ring_nf at a b ⊢ <;> omega
