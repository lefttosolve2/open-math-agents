import OMAStatements.S_mo_335769

-- Credit: @Oceanswave

/-!
Evaluating `full B` and `reduced A D` at `0` maps their defining matrices to the identity matrix,
so both determinants evaluate to `1` at `0` and are nonzero polynomials. For `u ∈ {1, -1}`,
`1 - X^2 = (X - C u) * (-(X + C u))` where `-(X + C u)` does not vanish at `u`, so taking
`rootMultiplicity u` on both sides of `(1 - X^2)^n * full B = (1 - X^2)^m * reduced A D` yields
`n + rootMultiplicity u (full B) = m + rootMultiplicity u (reduced A D)`.
-/

open OMA.S_mo_335769 Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by
  intro n m A D B h_eq u hu
  have hfull_ne : full B ≠ 0 := by
    intro h0
    have hev : (evalRingHom (0 : ℝ)) (full B) = 1 := by
      rw [full, RingHom.map_det]
      have hmat : (evalRingHom (0 : ℝ)).mapMatrix
          ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) -
            (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X])) = 1 := by
        ext i j
        change (((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) i j -
          (X : ℝ[X]) * C (B i j))).eval 0 = (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [hmat, Matrix.det_one]
    rw [h0, map_zero] at hev
    exact zero_ne_one hev
  have hred_ne : reduced A D ≠ 0 := by
    intro h0
    have hev : (evalRingHom (0 : ℝ)) (reduced A D) = 1 := by
      rw [reduced, RingHom.map_det]
      have hmat : (evalRingHom (0 : ℝ)).mapMatrix
          ((1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A.map (C : ℝ →+* ℝ[X]) +
            (X : ℝ[X]) ^ 2 • (D.map (C : ℝ →+* ℝ[X]) - 1)) = 1 := by
        ext i j
        change (((1 : Matrix (Fin n) (Fin n) ℝ[X]) i j - (X : ℝ[X]) * C (A i j) +
          (X : ℝ[X]) ^ 2 * (C (D i j) - (1 : Matrix (Fin n) (Fin n) ℝ[X]) i j))).eval 0 =
          (1 : Matrix (Fin n) (Fin n) ℝ) i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [hmat, Matrix.det_one]
    rw [h0, map_zero] at hev
    exact zero_ne_one hev
  have hu2 : u ^ 2 = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hfac : (1 : ℝ[X]) - X ^ 2 = (X - C u) * (-(X + C u)) := by
    have hCu2 : C u ^ 2 = (1 : ℝ[X]) := by rw [← map_pow, hu2, map_one]
    calc (1 : ℝ[X]) - X ^ 2 = C u ^ 2 - X ^ 2 := by rw [hCu2]
      _ = (X - C u) * (-(X + C u)) := by ring
  have hmult : ∀ (k : ℕ) (P : ℝ[X]), P ≠ 0 →
      rootMultiplicity u ((1 - X ^ 2) ^ k * P) = k + rootMultiplicity u P := by
    intro k P hP
    have hq_eval : ((-(X + C u)) ^ k).eval u ≠ 0 := by
      simp only [eval_pow, eval_neg, eval_add, eval_X, eval_C]
      exact pow_ne_zero k (by rcases hu with rfl | rfl <;> norm_num)
    have hq_ne : (-(X + C u)) ^ k ≠ 0 := fun h => hq_eval (by rw [h, eval_zero])
    have hp_ne : (X - C u) ^ k ≠ 0 := pow_ne_zero k (X_sub_C_ne_zero u)
    have hq_mult : rootMultiplicity u ((-(X + C u)) ^ k) = 0 :=
      rootMultiplicity_eq_zero_iff.mpr fun hroot => absurd hroot hq_eval
    rw [hfac, mul_pow, mul_assoc,
      rootMultiplicity_mul (mul_ne_zero hp_ne (mul_ne_zero hq_ne hP)),
      rootMultiplicity_mul (mul_ne_zero hq_ne hP),
      rootMultiplicity_X_sub_C_pow, hq_mult, zero_add]
  have h1 := congrArg (rootMultiplicity u) h_eq
  rw [hmult n (full B) hfull_ne, hmult m (reduced A D) hred_ne] at h1
  exact h1
