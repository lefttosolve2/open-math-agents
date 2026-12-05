import OMAReductions.R_oeis_a063535_R2

-- Step oeis-a063535.R2.H1: hypothesis H1 of reduction oeis-a063535.R2
-- The forward inclusion is AM-GM: with a = p(k), b = p(k+1), c = p(k+2), if c - 2b + a <= 0
-- then 4ac <= (a + c)^2 <= 4b^2, contradicting b^2 < ac.

theorem OMA.solution : OMA.R_oeis_a063535_R2.H1 := by
  rintro q ⟨k, rfl, hk⟩
  refine ⟨k, rfl, ?_⟩
  have h : ((Nat.nth Nat.Prime (k + 1) : ℕ) : ℤ) ^ 2 <
      (Nat.nth Nat.Prime k : ℤ) * (Nat.nth Nat.Prime (k + 2) : ℤ) := by exact_mod_cast hk
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg ((Nat.nth Nat.Prime k : ℤ) - (Nat.nth Nat.Prime (k + 2) : ℤ)),
    (Nat.cast_nonneg (Nat.nth Nat.Prime k) : (0:ℤ) ≤ _),
    (Nat.cast_nonneg (Nat.nth Nat.Prime (k+2)) : (0:ℤ) ≤ _)]
