import OMAReductions.R_arxiv_1906_05798_R1

-- Step arxiv-1906.05798.R1.H1: hypothesis H1 of reduction arxiv-1906.05798.R1
-- Credit: @Greenwoodyy
-- H1 := ∀ n : ℕ, Odd n → cardDistinctFactors n ≤ 1 → ¬ IsStrongAlpha n
-- With at most one distinct prime factor both coefficients equal one, so sigma n = n,
-- which fails for n = 1 (no room for the coefficients) and for n > 1 (the divisor 1 is extra).

open OMA.S_arxiv_1906_05798 ArithmeticFunction in
theorem OMA.solution : OMA.R_arxiv_1906_05798_R1.H1 := by
  intro n _ hω hs
  obtain ⟨hn, a₁, a₂, h₁, h₂, hmax, heq⟩ := hs
  have ha₁ : a₁ = 1 := by have := le_of_max_le_left hmax; omega
  have ha₂ : a₂ = 1 := by have := le_of_max_le_right hmax; omega
  subst ha₁ ha₂
  simp only [one_mul] at heq
  rcases Nat.lt_or_ge 1 n with h | h
  · have hsum : sigma 1 n = ∑ d ∈ n.properDivisors, d + n := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hone : 1 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; exact ⟨one_dvd n, h⟩
    have hpos : 1 ≤ ∑ d ∈ n.properDivisors, d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hone
    omega
  · have h1 : n = 1 := by omega
    subst h1
    have : cardDistinctFactors 1 = 0 := by simp
    have := le_of_max_le_left hmax
    omega
