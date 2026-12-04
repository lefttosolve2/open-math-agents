import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R3
-- Credit: @Mortis77
-- H1 := ∀ n k p : ℕ, p.Prime → k < n →     (Nat.descFactorial n (k + 1)).factorization p =       ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)

/-!
For `k < n` every factor `n - i` with `i ≤ k` is nonzero, so
`n.descFactorial (k + 1) = ∏ i ∈ range (k + 1), (n - i)` has, at each prime `p`, the
valuation of a product of nonzero factors, i.e. the sum of the valuations of the factors.

No induction on `k` is needed: `Nat.descFactorial_eq_prod_range` writes the falling
factorial as a product and `Nat.factorization_prod_apply` splits the valuation over it.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R3.H1 := by
  intro n k p hp hk
  rw [Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Nat.factorization_def (n - i) hp
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
