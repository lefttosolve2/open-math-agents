import OMAStatements.S_oeis_a191526

/-!
Proof of the conjectured recurrence for OEIS A191526.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

open OMA.S_oeis_a191526

open PowerSeries

theorem sqS (R : PowerSeries ℚ) (hR : constantCoeff R = 1) :
    ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)) ^ 2 = R := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (R - 1) = 0
    simp [hR])
  rw [← subst_pow hs, pow_two, ← binomialSeries_add]
  norm_num
  rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, binomialSeries_nat, pow_one,
    ← coe_substAlgHom hs, map_add, map_one, coe_substAlgHom, subst_X hs]
  ring

theorem dnum (k : ℕ) [k.AtLeastTwo] :
    (PowerSeries.derivative ℚ) (no_index (OfNat.ofNat k : ℚ⟦X⟧)) = 0 := by
  rw [← Nat.cast_ofNat]; exact Derivation.map_natCast _ _

theorem ccnum (k : ℕ) [k.AtLeastTwo] :
    constantCoeff (no_index (OfNat.ofNat k : ℚ⟦X⟧)) = OfNat.ofNat k := map_ofNat _ k


theorem cX1 (F : ℚ⟦X⟧) (m : ℕ) :
    coeff m (X * (PowerSeries.derivative ℚ) F) = (m : ℚ) * coeff m F := by
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cX2 (F : ℚ⟦X⟧) (m : ℕ) :
    coeff m (X * (X * (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) F))) =
      (m : ℚ) * ((m : ℚ) - 1) * coeff m F := by
  rcases m with _ | _ | m
  · simp
  · rw [coeff_succ_X_mul]; simp
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a191526.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 with hDdef
  set A : ℚ⟦X⟧ := (-1 + 3 * X - 2 * X ^ 2 + (1 + X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 4 * X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = -1 + 3 * X - 2 * X ^ 2 + (1 + X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (-4 * X ^ 3 * A + 2 * X ^ 2 * A - 8 * X * A + 4 * A) = (-2 * X ^ 2 + X * S + 3 * X + S - 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-4 * X ^ 2 + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (-4 * X ^ 3 * dA + 2 * X ^ 2 * dA - 8 * X * dA + 4 * dA) = (12 * X ^ 2 * A - 4 * X * A + X * dS - 4 * X + 8 * A + S + dS + 3) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul,
      PowerSeries.derivative_X, smul_eq_mul, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-8 * X) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul,
      PowerSeries.derivative_X, smul_eq_mul, ← hdS] at h
    linear_combination h
  have hA2' : (-4 * X ^ 3 * d2A + 2 * X ^ 2 * d2A - 8 * X * d2A + 4 * d2A) = (24 * X ^ 2 * dA + 24 * X * A - 8 * X * dA + X * d2S - 4 * A + 16 * dA + 2 * dS + d2S - 4) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, dnum, nsmul_eq_mul,
      PowerSeries.derivative_X, smul_eq_mul, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 - 8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, map_neg, dnum,
      PowerSeries.derivative_X, smul_eq_mul, ← hdS, ← hd2S] at h
    linear_combination h
  have key : (-4 : ℚ⟦X⟧) * (2 * X - 1) ^ 2 * S ^ 3 * ((12 * X ^ 6 * d2A + 32 * X ^ 5 * dA + 8 * X ^ 4 * A + 6 * X ^ 4 * dA + 21 * X ^ 4 * d2A - 18 * X ^ 3 * A - 34 * X ^ 3 * dA + 46 * X ^ 2 * A + 12 * X ^ 2 * dA - 6 * X ^ 2 * d2A - 60 * X * A + 20 * X * dA) - (-20 * X ^ 2 + 20 * X)) = 0 := by
    let B : ℚ⟦X⟧ := 2 * X - 1
    let F := 3 * X ^ 2 * B ^ 2 * (2 * X + 1)
    let G := F * (1 + X)
    linear_combination
      2 * F * S ^ 3 * hA2' +
      4 * X * B * (5 - 3 * X - 20 * X ^ 2) * S ^ 3 * hA1' +
      4 * X * (5 - 32 * X + 56 * X ^ 2) * S ^ 3 * hA0' +
      G * S ^ 2 * hS2' +
      (G * (4 * X - S * dS) + 2 * X * B * (5 - X - 23 * X ^ 2 - 8 * X ^ 3) * S ^ 2) * hS1' +
      (8 * X ^ 2 * (8 * X ^ 2 + 19 * X - 7) * S ^ 2 - 96 * X ^ 4 * (1 + X) * B) * hS0'
  have hL : (C (20 : ℚ) * (X * dA) + C (-6 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-60 : ℚ) * A + C (12 : ℚ) * (X * dA)) + X ^ 2 * (C (46 : ℚ) * A + C (-34 : ℚ) * (X * dA) + C (21 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (-18 : ℚ) * A + C (6 : ℚ) * (X * dA)) + X ^ 4 * (C (8 : ℚ) * A + C (32 : ℚ) * (X * dA) + C (12 : ℚ) * (X * (X * d2A))) = C (20 : ℚ) * X ^ 1 + C (-20 : ℚ) * X ^ 2 := by
    have hb : (2 * X - 1 : ℚ⟦X⟧) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp [ccnum] at this
    have h4 : (-4 : ℚ⟦X⟧) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp [ccnum] at this
    have hm := mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hb)) (pow_ne_zero 3 hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 5)) hL
  simp only [map_add, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul',
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

