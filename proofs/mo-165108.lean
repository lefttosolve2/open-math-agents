import OMAStatements.S_mo_165108

open OMA.S_mo_165108

private theorem cubic_product (w A B C : ℂ) (hs : w ^ 2 + w + 1 = 0)
    (h₃ : w ^ 3 = 1) :
    (A + B + C) * (A + w * B + w ^ 2 * C) * (A + w ^ 2 * B + w * C) =
      A ^ 3 + B ^ 3 + C ^ 3 - 3 * A * B * C := by
  have h₄ : w ^ 4 = w := by linear_combination w * h₃
  have h :
      (A + w * B + w ^ 2 * C) * (A + w ^ 2 * B + w * C) =
        A ^ 2 + B ^ 2 + C ^ 2 - A * B - A * C - B * C := by
    linear_combination (A * (B + C) + B * C) * hs +
      (B ^ 2 + C ^ 2) * h₃ + B * C * h₄
  rw [mul_assoc, h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  intro x y z
  let w := Complex.exp (2 * Real.pi * Complex.I / 3)
  have h₃ : w ^ 3 = 1 := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) =
        2 * Real.pi * Complex.I := by
      push_cast
      ring1
    exact (congrArg Complex.exp harg).trans Complex.exp_two_pi_mul_I
  have hw : w ≠ 1 := by
    intro hw
    have he := congrArg Complex.im hw
    unfold w at he
    rw [Complex.exp_im] at he
    have hangle : (2 * Real.pi * Complex.I / 3 : ℂ) =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring1
    have hre : ((2 * Real.pi * Complex.I / 3 : ℂ)).re = 0 := by
      rw [hangle]
      simp [Complex.mul_re]
    have him : ((2 * Real.pi * Complex.I / 3 : ℂ)).im = 2 * Real.pi / 3 := by
      rw [hangle]
      simp [Complex.mul_im]
    rw [hre, him, Real.exp_zero, one_mul, Complex.one_im] at he
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne' he
  have hs : w ^ 2 + w + 1 = 0 := by
    have h : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination h₃
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hw)
  change F (x ^ 3) (y ^ 3) (z ^ 3) = ∏ i : Fin 3, ∏ j : Fin 3,
    (x + w ^ (i : ℕ) * y + w ^ (j : ℕ) * z)
  have inner (a : ℂ) : (∏ j : Fin 3, (a + w ^ (j : ℕ) * z)) = a ^ 3 + z ^ 3 := by
    simpa [Fin.prod_univ_succ, mul_assoc] using cubic_product w a z 0 hs h₃
  simp_rw [inner]
  let A := x ^ 3 + y ^ 3 + z ^ 3
  let B := 3 * x ^ 2 * y
  let C := 3 * x * y ^ 2
  have h₄ : w ^ 4 = w := by linear_combination w * h₃
  have h₆ : w ^ 6 = 1 := by linear_combination (w ^ 3 + 1) * h₃
  have h₀ : (x + y) ^ 3 + z ^ 3 = A + B + C := by dsimp [A, B, C]; ring
  have h₁ : (x + w * y) ^ 3 + z ^ 3 = A + w * B + w ^ 2 * C := by
    dsimp [A, B, C]
    linear_combination y ^ 3 * h₃
  have h₂ : (x + w ^ 2 * y) ^ 3 + z ^ 3 = A + w ^ 2 * B + w * C := by
    dsimp [A, B, C]
    linear_combination y ^ 3 * h₆ + 3 * x * y ^ 2 * h₄
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.zero_add, pow_zero, pow_one, one_mul, mul_one]
  rw [h₀, h₁, h₂, ← mul_assoc, cubic_product w A B C hs h₃]
  dsimp [F, A, B, C]
  ring
