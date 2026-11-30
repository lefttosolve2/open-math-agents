import OMAStatements.S_mo_193974

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193974.main) := by
  intro h
  have hcos := Real.quadratic_root_cos_pi_div_five
  have hsin₁ : Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) = Real.cos (2 * Real.pi / 5) := by
    rw [← Real.cos_pi_div_two_sub]
    push_cast
    congr 1
    ring
  have hsin₃ : Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) = Real.cos (Real.pi / 5) := by
    rw [← Real.cos_pi_div_two_sub]
    push_cast
    congr 1
    ring
  have hdouble : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  have hdep : ∃ p q r : ℚ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) ∧
      (p : ℝ) * Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) +
        (q : ℝ) * Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) + (r : ℝ) = 0 := by
    refine ⟨1, -1, 1 / 2, Or.inl one_ne_zero, ?_⟩
    rw [hsin₁, hsin₃, hdouble]
    push_cast
    nlinarith only [hcos]
  have heq := h (1 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdep
  norm_num at heq
