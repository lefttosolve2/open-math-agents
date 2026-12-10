import OMAReductions.R_oeis_a366032_R1

open OMA.S_oeis_a366032

-- Step oeis-a366032.R1.H3: hypothesis H3 of reduction oeis-a366032.R1
-- Credit: @circular-reference-101

theorem a366032_bottom (k : ℕ) :
    replacementBottom 3 k = Nat.dist 1 (Nat.dist 3 k) := by
  simp [replacementBottom, primePrefix,
    bottom, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.dist]

theorem a366032_least : IsLeast (replacements 3) 7 := by
  have h2 : primeAt (3 - 1) = 3 := by
    simp [primeAt, Nat.nth_prime_one_eq_three]
  constructor
  · refine ⟨by rw [h2]; norm_num, by decide, ?_⟩
    rw [a366032_bottom]; decide
  · rintro k ⟨hk1, hk2, hk3⟩
    rw [h2] at hk1
    rw [a366032_bottom] at hk3
    obtain ⟨j, rfl⟩ := hk2
    by_contra hlt
    have : j = 2 := by omega
    subst this
    exact hk3 (by decide)

theorem OMA.solution : OMA.R_oeis_a366032_R1.H3 := by
  refine ⟨7, a366032_least, ?_⟩
  simp [primeAt, Nat.nth_prime_two_eq_five]
