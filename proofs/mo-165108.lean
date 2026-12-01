import OMAStatements.S_mo_165108

-- Credit: @Oceanswave
/-! Direct proof of `mo-165108`: factorization of `(x^3 + y^3 + z^3)^3 - 27 x^3 y^3 z^3` over cube roots of unity. -/

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  intro x y z
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have hω1 : ω ≠ 1 := by
    simpa only [Nat.cast_one, mul_one, Nat.cast_ofNat] using
      (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 3) (by decide)).not.mpr (by decide)
  have hω : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp (by linear_combination hω3 : (ω - 1) * (ω ^ 2 + ω + 1) = 0)).resolve_left (sub_ne_zero.mpr hω1)
  have h1 : ∀ u : ℂ, ∏ j : Fin 3, (u + ω ^ (j : ℕ) * z) = u ^ 3 + z ^ 3 := fun u => by
    rw [Fin.prod_univ_three]; change (u + ω ^ 0 * z) * (u + ω ^ 1 * z) * (u + ω ^ 2 * z) = u ^ 3 + z ^ 3
    linear_combination (u ^ 2 * z + ω * u * z ^ 2 + (ω - 1) * z ^ 3) * hω
  simp_rw [h1]; rw [Fin.prod_univ_three]
  change (x ^ 3 + y ^ 3 + z ^ 3) ^ 3 - 27 * x ^ 3 * y ^ 3 * z ^ 3 =
    ((x + ω ^ 0 * y) ^ 3 + z ^ 3) * ((x + ω ^ 1 * y) ^ 3 + z ^ 3) * ((x + ω ^ 2 * y) ^ 3 + z ^ 3)
  let A := x ^ 3 + y ^ 3 + z ^ 3; let B := 3 * x ^ 2 * y; let C := 3 * x * y ^ 2
  rw [show (x + ω ^ 0 * y) ^ 3 + z ^ 3 = A + B + C by dsimp only [A, B, C]; ring,
    show (x + ω ^ 1 * y) ^ 3 + z ^ 3 = A + ω * B + ω ^ 2 * C by dsimp only [A, B, C]; linear_combination (ω - 1) * y ^ 3 * hω,
    show (x + ω ^ 2 * y) ^ 3 + z ^ 3 = A + ω ^ 2 * B + ω * C by dsimp only [A, B, C]; linear_combination (ω * (ω - 1) * 3 * x * y ^ 2 + (ω ^ 3 + 1) * (ω - 1) * y ^ 3) * hω,
    mul_assoc (A + B + C),
    show (A + ω * B + ω ^ 2 * C) * (A + ω ^ 2 * B + ω * C) = A ^ 2 + B ^ 2 + C ^ 2 - A * B - A * C - B * C by
      linear_combination (A * B + A * C + (ω - 1) * (B ^ 2 + C ^ 2) + (ω ^ 2 - ω + 1) * B * C) * hω]
  dsimp only [A, B, C]; ring
