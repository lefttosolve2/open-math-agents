import OMAStatements.S_mo_195560

theorem OMA.solution : type_of% @OMA.S_mo_195560.main := by
  intro X E S _ _ _ r p dx de ds H D K z h k t n m hK hdegree restrictH restrictD
    divisor relation pushBase pushZ hn hm

  have pushSquare (a : S) : de (p a * z ^ 2) = -ds (a * n) := by
    have reduce : p a * z ^ 2 = -(p (a * n) * z) - p (a * m) := by
      simp only [map_mul]
      linear_combination p a * relation
    rw [reduce, map_sub, map_neg, pushZ, pushBase, sub_zero]
  have pushCube : de (z ^ 3) = ds (n * n) - ds m := by
    have reduce : z ^ 3 = -(p n * z ^ 2) - p m * z := by
      linear_combination z * relation
    rw [reduce, map_sub, map_neg, pushSquare, pushZ, neg_neg]

  have degreeDH3 : dx (D * H ^ 3) = 0 := by
    rw [divisor, map_pow, restrictH, ← map_pow, pushBase]
  have degreeD2H2 : dx (D * (H ^ 2 * D)) = -ds (h ^ 2) := by
    rw [divisor, map_mul, map_pow, restrictH, restrictD, ← map_pow, mul_neg,
      map_neg, pushZ]
  have degreeD3H : dx (D * (H * D ^ 2)) = -ds (h * n) := by
    rw [divisor, map_mul, map_pow, restrictH, restrictD, neg_sq, pushSquare]
  have degreeD4 : dx (D * D ^ 3) = -(ds (n * n) - ds m) := by
    rw [divisor, map_pow, restrictD, show (-z) ^ 3 = -(z ^ 3) by ring, map_neg, pushCube]

  have expand : K ^ 4 =
      (625 : ℕ) • H ^ 4 - (500 : ℕ) • (D * H ^ 3) +
        (150 : ℕ) • (D * (H ^ 2 * D)) - (20 : ℕ) • (D * (H * D ^ 2)) + D * D ^ 3 := by
    rw [hK]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have surface : (150 : ℕ) • h ^ 2 - (20 : ℕ) • (h * n) + (n * n - m) =
      (65 : ℕ) • h ^ 2 - (15 : ℕ) • (h * k) + t := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    rw [hn] at hm ⊢
    linear_combination -hm
  have surfaceDegree := congrArg ds surface
  simp only [map_add, map_sub, map_nsmul] at surfaceDegree
  rw [expand]
  simp only [map_add, map_sub, map_nsmul, hdegree, degreeDH3, degreeD2H2, degreeD3H,
    degreeD4]
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at surfaceDegree ⊢
  linear_combination -surfaceDegree
