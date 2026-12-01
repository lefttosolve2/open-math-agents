import OMAStatements.S_oeis_a121177

-- Problem: A121177: Catapolyoctagons (see Cyvin et al. for precise definition).
-- Upstream: formal-conjectures statements/oeis-a121177.lean:0 (declaration OMA.S_oeis_a121177.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n _
  have e1 : (-1 : ℚ) ^ (2 * n) = 1 := by
    rw [pow_mul, neg_sq, one_pow]
    norm_num
  have e2 : (2 * n / 2 : ℕ) = n := by omega
  have e3 : ((5 : ℚ) ^ (((n : ℕ) : ℤ) - 1)) = (5 : ℚ) ^ n / 5 := by
    rw [zpow_sub₀ (by norm_num : (5 : ℚ) ≠ 0), zpow_natCast, zpow_one]
  show (1 / 2 : ℚ) * (3 - 2 * (-1 : ℚ) ^ (2 * n)) * ((5 : ℚ) ^ (((2 * n / 2 : ℕ) : ℤ) - 1)) - 1 / 2 = _
  rw [e1, e2, e3]
  ring
