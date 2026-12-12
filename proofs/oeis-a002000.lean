import OMAStatements.S_oeis_a002000

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a002000.lean (via LTS Wiki)
open OMA.S_oeis_a002000
theorem OMA.solution : type_of% @OMA.S_oeis_a002000.main := by
  have h (n : ℕ) : (3 : ℤ) ^ (2*n+2) ∣ a n + 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      use k * (3^(2*n)*3*k-1)^2
      simp only [Nat.mul_succ, pow_add] at hk ⊢
      rw [a, eq_sub_of_add_eq hk]
      ring
  intro n r hr
  apply Int.modEq_iff_dvd.mpr
  apply (pow_dvd_pow 3 (show n+r+2 ≤ 2*n+2 by omega)).trans
  simpa using dvd_sub (h n) ((pow_dvd_pow 3 (show 2*n+2 ≤ 2*(n+1)+2 by omega)).trans (h (n+1)))
