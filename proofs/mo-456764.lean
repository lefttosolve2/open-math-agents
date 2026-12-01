import OMAStatements.S_mo_456764

-- Problem: Sylvester-Lipschitz integrality, the cases k = 1 and k = 2
-- Upstream: formal-conjectures statements/mo-456764.lean:0 (declaration OMA.S_mo_456764.main)
-- Credit: @borkchop (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  interval_cases k
  · have key : ∀ r : ZMod 12, r ^ 2 * (r ^ 2 - 1) = 0 := by decide
    obtain ⟨m, hm⟩ : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact key _)
    refine ⟨m, ?_⟩
    have hq : ((a : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 1)) = 12 * m := by exact_mod_cast hm
    rw [bernoulli_two]
    push_cast
    linear_combination hq / 12
  · have key : ∀ r : ZMod 120, r ^ 3 * (r ^ 4 - 1) = 0 := by
      set_option maxRecDepth 100000 in decide
    obtain ⟨m, hm⟩ : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 120).mp (by push_cast; exact key _)
    refine ⟨-m, ?_⟩
    have hq : ((a : ℚ) ^ 3 * ((a : ℚ) ^ 4 - 1)) = 120 * m := by exact_mod_cast hm
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    push_cast
    linear_combination -hq / 120
