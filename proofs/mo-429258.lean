import OMAStatements.S_mo_429258

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have hc : ∀ n : ℕ, ∃ a b : ℤ, 0 < (a : ℝ) * 1 * Real.pi + b ∧
      (a : ℝ) * 1 * Real.pi + b < 1 / (n.factorial : ℝ) := by
    intro n
    obtain ⟨j, k, hk, -, habs⟩ :=
      Real.exists_int_int_abs_mul_sub_le Real.pi (n := n.factorial) (Nat.factorial_pos n)
    have hne : (k : ℝ) * Real.pi - j ≠ 0 := by
      intro h0
      apply irrational_pi
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      refine ⟨(j : ℚ) / k, ?_⟩
      push_cast
      rw [div_eq_iff hk']
      linarith
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hlt : 1 / ((n.factorial : ℝ) + 1) < 1 / (n.factorial : ℝ) :=
      one_div_lt_one_div_of_lt hf (by linarith)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine ⟨-k, j, ?_, ?_⟩
      · push_cast; linarith
      · have : |(k : ℝ) * Real.pi - j| = -((k : ℝ) * Real.pi - j) := abs_of_neg hneg
        push_cast
        linarith
    · refine ⟨k, -j, ?_, ?_⟩
      · push_cast; linarith
      · have : |(k : ℝ) * Real.pi - j| = (k : ℝ) * Real.pi - j := abs_of_pos hpos
        push_cast
        linarith
  have := h 1 hc
  simp at this
