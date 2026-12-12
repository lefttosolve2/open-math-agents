import OMAStatements.S_mo_146190

-- Problem: Computing intersection of cycles on the product of Grassmannians/Deligne-Lusztig varieties
-- Upstream: formal-conjectures statements/mo-146190.lean:0 (declaration OMA.S_mo_146190.main)
-- Credit: @HamsaOmar-dev (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146190.main) := by
  intro h
  obtain ⟨hmain, -, -⟩ := h
  have h321 := hmain 3 1 2 (by norm_num) (by norm_num) Nat.prime_two
  have hd0 : OMA.S_mo_146190.d 3 0 = -2 := by
    unfold OMA.S_mo_146190.d
    norm_num
  have hd1 : OMA.S_mo_146190.d 2 1 = 1 / 2 := by
    unfold OMA.S_mo_146190.d
    norm_num
  have hg0 : OMA.S_mo_146190.gaussian 2 3 0 = 1 := rfl
  have hg1 : OMA.S_mo_146190.gaussian 2 3 1 = 7 := by decide
  have e1 : (2 : ℝ) ^ ((-2 : ℝ)) = 1 / 4 := by
    rw [show ((-2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have e2 : (2 : ℝ) ^ ((1 / 2 : ℝ)) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hconj : OMA.S_mo_146190.conjecturedDegree 3 1 2 = 3 / 4 + 7 * Real.sqrt 2 := by
    unfold OMA.S_mo_146190.conjecturedDegree
    norm_num [Finset.sum_range_succ, hd0, hd1, hg0, hg1, e1, e2]
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, |(OMA.S_mo_146190.intersectionDegree 3 1 2 : ℝ)| = (m : ℝ) := by
    refine ⟨Int.natAbs (OMA.S_mo_146190.intersectionDegree 3 1 2), ?_⟩
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hm, hconj] at h321
  have h1 : (4 * (m : ℝ) - 3) = 28 * Real.sqrt 2 := by linarith
  have h2 : ((4 * (m : ℝ) - 3)) ^ 2 = 1568 := by
    rw [h1, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2z : ((4 * (m : ℤ) - 3)) ^ 2 = 1568 := by
    exact_mod_cast h2
  have hmod : ((4 * (m : ℤ) - 3) ^ 2) % 8 = 1 := by
    have hexp : (4 * (m : ℤ) - 3) ^ 2 = 16 * (m : ℤ) ^ 2 - 24 * (m : ℤ) + 9 := by ring
    rw [hexp]
    omega
  rw [h2z] at hmod
  norm_num at hmod
