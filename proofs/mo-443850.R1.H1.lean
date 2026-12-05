import OMAReductions.R_mo_443850_R1

-- Step mo-443850.R1.H1: hypothesis H1 of reduction mo-443850.R1
-- Credit: @markgoho
-- H1 := ∀ p m : ℕ, p.Prime → 31 ≤ p → m.Prime → m % 4 = 1 →     p < 4 * m → 2 * m < p → ∃ a ≤ 2 * m, 5 * m ∣ p ^ 2 + a ^ 2

theorem OMA.solution : OMA.R_mo_443850_R1.H1 := by
  exact OMA.R_mo_443850_R1.split_prime_supplies_root
