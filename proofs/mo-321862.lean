import OMAStatements.S_mo_321862

-- Problem: Euler's quadratic progression of forty distinct primes
-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- Primality: check each of the 40 values with norm_num. Injectivity: n^2 - n + 41 is strictly
-- increasing for n >= 1.

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  have key : ∀ a b : ℕ, 1 ≤ a → a < b → a ^ 2 - a + 41 < b ^ 2 - b + 41 := by
    intro a b ha hab
    have h1 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    have h2 : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
    zify [h1, h2]
    nlinarith
  refine ⟨fun n hn => ?_, fun a ha b hb h => ?_⟩
  · rw [Finset.mem_Icc] at hn
    obtain ⟨h1, h2⟩ := hn
    interval_cases n <;> norm_num
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := key a b ha.1 hlt
      simp only at h
      omega
    · have := key b a hb.1 hlt
      simp only at h
      omega
