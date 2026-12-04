import OMAStatements.S_mo_121134

-- Problem: mo-121134
-- Upstream: formal-conjectures statements/mo-121134.lean (declaration OMA.S_mo_121134.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Multiply by -(1 + k): (k - 1)^-1 would be integrable across k = 1, which it is not.
-/

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro h
  have h2 : IntervalIntegrable (fun k : ℝ => (-(1 + k)) * (1 / (1 - k ^ 2))) MeasureTheory.volume (1/2) (3/2) :=
    h.continuousOn_mul (by fun_prop)
  have h3 : IntervalIntegrable (fun k : ℝ => (k - 1)⁻¹) MeasureTheory.volume (1/2) (3/2) := by
    rw [intervalIntegrable_iff] at h2 ⊢
    refine h2.congr_fun (fun k hk => ?_) measurableSet_uIoc
    have hk1 : (1/2 : ℝ) < k := by
      rw [Set.uIoc_of_le (by norm_num)] at hk
      exact hk.1
    have hne : 1 + k ≠ 0 := by linarith
    by_cases hk2 : k = 1
    · subst hk2
      norm_num
    · have hsub : k - 1 ≠ 0 := sub_ne_zero.mpr hk2
      have hsq : 1 - k ^ 2 ≠ 0 := by
        intro h0
        have : (k - 1) * (1 + k) = 0 := by linear_combination -h0
        rcases mul_eq_zero.mp this with h | h
        · exact hsub h
        · exact hne h
      field_simp
      ring
  rw [intervalIntegrable_sub_inv_iff] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · exact h3 (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩))
