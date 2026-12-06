import OMAStatements.S_mse_4655227

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hca : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have h1 : Real.pi / 3 < Real.arccos (1 / 3) := by
    by_contra h
    push Not at h
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith) h
    rw [Real.cos_pi_div_three, hca] at hle
    norm_num at hle
  have h2 : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    set θ : ℝ := 2 * Real.pi / 5
    have hθ0 : 0 < θ := by positivity
    have hθpi : θ ≤ Real.pi := by dsimp [θ]; linarith
    have hcos_lt_one : Real.cos θ < 1 := by
      simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθpi hθ0
    have hcos32 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
      have heq : 3 * θ = -(2 * θ) + 2 * Real.pi := by dsimp [θ]; ring
      rw [heq, Real.cos_add_two_pi, Real.cos_neg]
    rw [Real.cos_three_mul, Real.cos_two_mul] at hcos32
    have hquad : 4 * Real.cos θ ^ 2 + 2 * Real.cos θ - 1 = 0 := by
      have hfac : (Real.cos θ - 1) * (4 * Real.cos θ ^ 2 + 2 * Real.cos θ - 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · linarith
      · exact h0
    by_contra h
    push Not at h
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (Real.arccos_le_pi _) h
    rw [hca] at hle
    nlinarith
  refine ⟨h1, h2, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hlt_r : (n : ℝ) < 6 := by nlinarith
  have hgt_r : (5 : ℝ) < (n : ℝ) := by nlinarith
  have hlt : n < 6 := by exact_mod_cast hlt_r
  have hgt : 5 < n := by exact_mod_cast hgt_r
  omega
