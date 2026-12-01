import OMAStatements.S_mo_346123

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  let g : ℤ := Int.gcd x (p : ℤ)
  have hpos := Int.gcd_pos_of_ne_zero_right x (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
  have hg : g ≠ 0 := by
    change (Int.gcd x (p : ℤ) : ℤ) ≠ 0
    exact_mod_cast hpos.ne'
  obtain ⟨y, q, hcop, hy, hq⟩ := Int.exists_gcd_one hpos
  change x = y * g at hy
  change (p : ℤ) = q * g at hq
  let a := Int.gcdA y q
  let b := Int.gcdB y q
  have hab : y * a + q * b = 1 := by
    have h := Int.gcd_eq_gcd_ab y q
    simpa [hcop, a, b] using h.symm
  have hdet : b * q - a * -y = 1 := by linear_combination hab
  have hdiv : (p : ℤ)^2 / g = q * q * g := by
    calc
      (p : ℤ)^2 / g = (q * q * g * g) / g := by rw [hq]; ring_nf
      _ = q * q * g := Int.mul_ediv_cancel _ hg
  refine ⟨!![b, a; -y, q], !![1, -(a * q); 0, 1], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, hdet]
    exact isUnit_one
  · simp [Matrix.det_fin_two_of]
  · change !![b, a; -y, q] * !![(p : ℤ), 0; x, (p : ℤ)] *
      !![1, -(a * q); 0, 1] = Matrix.diagonal ![g, (p : ℤ)^2 / g]
    rw [hdiv, hq, hy, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
      linear_combination g * hab
    · simp
      linear_combination -(a * q * g) * hab
    · simp
      ring
    · simp
      ring
