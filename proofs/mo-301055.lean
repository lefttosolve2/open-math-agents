import OMAStatements.S_mo_301055

-- Problem: Complexity of computing roots in general rings
-- Upstream: formal-conjectures statements/mo-301055.lean:0 (declaration OMA.S_mo_301055.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  classical
  intro K _ _ k hcard x hx
  rcases hx with ⟨a, rfl⟩
  by_cases ha : a = 0
  · simp [ha]
  · have hunit : a ^ (Fintype.card Kˣ) = 1 := by
      have hu : (Units.mk0 a ha) ^ (Fintype.card Kˣ) = 1 := pow_card_eq_one
      have hv := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
      exact hv
    have hcardu : Fintype.card Kˣ = 4 * k + 2 := by
      rw [Fintype.card_units, hcard]
      omega
    rw [hcardu] at hunit
    calc
      ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 2) * a ^ 2 := by ring
      _ = 1 * a ^ 2 := by rw [hunit]
      _ = a ^ 2 := one_mul _
