import OMAReductions.R_mo_281938_R1_H3_R1

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R1.H1 := by
  intro h p q a b hp hq hpq ha hb ε hε hirr hpeq hqeq
  have hnot : ∀ (r c : ℕ), r.Prime → (r : ℝ) ^ ε = ((c : ℝ) + 1) / (c : ℝ) → ¬ (r = 2 ∧ c = 1) := by
    rintro r c hr hreq ⟨rfl, rfl⟩
    have h2 : (2 : ℝ) ^ ε = (2 : ℝ) := by
      norm_num at hreq
      exact hreq
    have hlog := congrArg Real.log h2
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hε1 : ε = 1 := by
      have : (ε - 1) * Real.log 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hlog2
    subst hε1
    exact hirr ⟨(1 : ℚ), by norm_num⟩
  have hpa : ¬ (p = 2 ∧ a = 1) := hnot p a hp hpeq
  have hqb : ¬ (q = 2 ∧ b = 1) := hnot q b hq hqeq
  have hlogp : ε * Real.log (p : ℝ) = Real.log (((a : ℝ) + 1) / (a : ℝ)) := by
    have := congrArg Real.log hpeq
    rwa [Real.log_rpow (Nat.cast_pos.mpr hp.pos)] at this
  have hlogq : ε * Real.log (q : ℝ) = Real.log (((b : ℝ) + 1) / (b : ℝ)) := by
    have := congrArg Real.log hqeq
    rwa [Real.log_rpow (Nat.cast_pos.mpr hq.pos)] at this
  apply h p q a b hp hq hpq ha hb hpa hqb
  rw [← hlogp, ← hlogq]
  ring
