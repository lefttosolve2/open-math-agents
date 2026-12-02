import OMAStatements.S_mo_165108

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  intro x y z
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hωne : ω ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h13 : (1 / 3 : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ hpi
      linear_combination hn
    have hre := congr_arg Complex.re h13
    simp at hre
    have : (1 : ℤ) = 3 * n := by
      have h' : (1 : ℝ) = 3 * (n : ℝ) := by linarith
      exact_mod_cast h'
    omega
  have hωsum : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne)
  have hωcube : ω ^ 3 - 1 = 0 := sub_eq_zero.mpr hω3
  have h3 : ∀ a b : ℂ, (a + b) * (a + ω * b) * (a + ω ^ 2 * b) = a ^ 3 + b ^ 3 := by
    intro a b
    linear_combination (a ^ 2 * b + a * b ^ 2 * ω) * hωsum + b ^ 3 * hωcube
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_mul, OMA.S_mo_165108.F]
  rw [h3 (x + y) z, h3 (x + ω * y) z, h3 (x + ω ^ 2 * y) z]
  set A := x + y
  set B := x + ω * y
  set C := x + ω ^ 2 * y
  have hS1 : A + B + C = 3 * x := by
    dsimp only [A, B, C]; linear_combination y * hωsum
  have hS2 : A * B + B * C + C * A = 3 * x ^ 2 := by
    dsimp only [A, B, C]; linear_combination (2 * x * y + y ^ 2 * ω) * hωsum
  have hS3 : A * B * C = x ^ 3 + y ^ 3 := h3 x y
  have hP3 : A ^ 3 + B ^ 3 + C ^ 3 = 3 * (x ^ 3 + y ^ 3) := by
    have h := calc A ^ 3 + B ^ 3 + C ^ 3
        = (A + B + C) ^ 3 - 3 * (A + B + C) * (A * B + B * C + C * A) + 3 * (A * B * C) := by ring
      _ = (3 * x) ^ 3 - 3 * (3 * x) * (3 * x ^ 2) + 3 * (x ^ 3 + y ^ 3) := by rw [hS1, hS2, hS3]
      _ = 3 * (x ^ 3 + y ^ 3) := by ring
    exact h
  have hQ3 : A ^ 3 * B ^ 3 + B ^ 3 * C ^ 3 + C ^ 3 * A ^ 3 =
      3 * (x ^ 3 + y ^ 3) ^ 2 - 27 * x ^ 3 * y ^ 3 := by
    have h := calc A ^ 3 * B ^ 3 + B ^ 3 * C ^ 3 + C ^ 3 * A ^ 3
        = (A * B + B * C + C * A) ^ 3 -
            3 * (A * B + B * C + C * A) * (A * B * C * (A + B + C)) +
            3 * (A * B * C) ^ 2 := by ring
      _ = (3 * x ^ 2) ^ 3 - 3 * (3 * x ^ 2) * ((x ^ 3 + y ^ 3) * (3 * x)) +
            3 * (x ^ 3 + y ^ 3) ^ 2 := by rw [hS1, hS2, hS3]
      _ = 3 * (x ^ 3 + y ^ 3) ^ 2 - 27 * x ^ 3 * y ^ 3 := by ring
    exact h
  calc (x ^ 3 + y ^ 3 + z ^ 3) ^ 3 - 27 * x ^ 3 * y ^ 3 * z ^ 3
      = (x ^ 3 + y ^ 3) ^ 3 + (3 * (x ^ 3 + y ^ 3) ^ 2 - 27 * x ^ 3 * y ^ 3) * z ^ 3 +
          3 * (x ^ 3 + y ^ 3) * z ^ 6 + z ^ 9 := by ring
    _ = (A * B * C) ^ 3 + (A ^ 3 * B ^ 3 + B ^ 3 * C ^ 3 + C ^ 3 * A ^ 3) * z ^ 3 +
          (A ^ 3 + B ^ 3 + C ^ 3) * z ^ 6 + z ^ 9 := by rw [hS3, hQ3, hP3]
    _ = (A ^ 3 + z ^ 3) * (B ^ 3 + z ^ 3) * (C ^ 3 + z ^ 3) := by ring
