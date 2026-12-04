import OMAReductions.R_oeis_a007531_R1

theorem OMA.solution : OMA.R_oeis_a007531_R1.H1 := by
  intro n k hk h
  have h720 : Nat.factorial k ≤ 720 :=
    le_trans (Nat.factorial_le hk) (by decide)
  have hn : n ≤ 9 := by
    by_contra hc
    have hc' : 10 ≤ n := by omega
    have h0 : 10 * 10 * n ≤ n * n * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul hc' hc')
    have h1 : n * n * n = n ^ 3 := by ring
    omega
  have key : ∀ n < 10, ∀ k < 7,
      n ^ 3 - n = Nat.factorial k → (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 9) := by
    decide
  have h2 := key n (by omega) k (by omega) h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact h2

