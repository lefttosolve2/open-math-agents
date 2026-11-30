import OMAStatements.S_mo_456764

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- k = 1: B_2 = 1/6, value a^2 (a^2 - 1) / 12, and 12 divides a^2 (a^2 - 1).
-- k = 2: B_4 = -1/30, value -a^3 (a^4 - 1) / 120, and 120 divides a^3 (a^4 - 1).
-- The divisibilities are checked on all residues in ZMod 12 and ZMod 120.

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  interval_cases k
  · have hb : bernoulli 2 = 1 / 6 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]
    have hd : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
      have h : ((a ^ 2 * (a ^ 2 - 1) : ℤ) : ZMod 12) = 0 := by
        push_cast
        generalize (a : ZMod 12) = x
        revert x
        decide
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp h
    refine ⟨a ^ 2 * (a ^ 2 - 1) / 12, ?_⟩
    rw [Int.cast_div hd (by norm_num)]
    norm_num [hb]
    ring
  · have hb : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    have h8 : (8 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      push_cast
      generalize (a : ZMod 8) = x
      revert x
      decide
    have h3 : (3 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast
      generalize (a : ZMod 3) = x
      revert x
      decide
    have h5 : (5 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      generalize (a : ZMod 5) = x
      revert x
      decide
    have hd : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
      generalize a ^ 3 * (a ^ 4 - 1) = t at h8 h3 h5 ⊢
      omega
    refine ⟨-(a ^ 3 * (a ^ 4 - 1) / 120), ?_⟩
    rw [Int.cast_neg, Int.cast_div hd (by norm_num)]
    norm_num [hb]
    ring
