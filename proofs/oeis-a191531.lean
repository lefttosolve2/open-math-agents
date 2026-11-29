import OMAStatements.S_oeis_a191531

/-!
Proof of the conjectured recurrence for OEIS A191531.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a191531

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

theorem two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  intro h; have := congrArg constantCoeff h; rw [ccnum] at this; simp at this

theorem le_aux (m c K : ℕ) (h : c ≤ K) : c ≤ m + K := by omega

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

theorem main_proof : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) ^ 2 - 3 * (n : ℚ)) * a n + (-2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 4) * a (n - 1)
      + (-3 * (n : ℚ) ^ 2 + 21 * (n : ℚ) - 32) * a (n - 2)
      + (8 * (n : ℚ) ^ 2 - 42 * (n : ℚ) + 52) * a (n - 3)
      + (-4 * (n : ℚ) ^ 2 + 20 * (n : ℚ) - 24) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 with hDdef
  set A : ℚ⟦X⟧ := (-1 + 2 * X + (1 - X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 4 * X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = -1 + 2 * X + (1 - X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (-2 * X ^ 3 * A + 5 * X ^ 2 * A - 4 * X * A + A) = (-X * S + 2 * X + S - 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-4 * X ^ 2 + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (-2 * X ^ 3 * dA + 5 * X ^ 2 * dA - 4 * X * dA + dA) = (6 * X ^ 2 * A - 10 * X * A - X * dS + 4 * A - S + dS + 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-8 * X) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (-2 * X ^ 3 * d2A + 5 * X ^ 2 * d2A - 4 * X * d2A + d2A) = (12 * X ^ 2 * dA + 12 * X * A - 20 * X * dA - X * d2S - 10 * A + 8 * dA - 2 * dS + d2S) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 - 8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((-4 * X ^ 6 * d2A - 16 * X ^ 5 * dA + 8 * X ^ 5 * d2A - 8 * X ^ 4 * A + 14 * X ^ 4 * dA - 3 * X ^ 4 * d2A - 2 * X ^ 3 * A + 6 * X ^ 3 * dA - 2 * X ^ 3 * d2A - 2 * X ^ 2 * A - 2 * X ^ 2 * dA + X ^ 2 * d2A + 6 * X * A - 2 * X * dA) - (-2 * X)) = 0 := by
    rw [hDdef]
    linear_combination (-128 * X ^ 12 * S ^ 3 + 896 * X ^ 11 * S ^ 3 - 2688 * X ^ 10 * S ^ 3 + 4448 * X ^ 9 * S ^ 3 - 4280 * X ^ 8 * S ^ 3 + 2160 * X ^ 7 * S ^ 3 - 136 * X ^ 6 * S ^ 3 - 512 * X ^ 5 * S ^ 3 + 312 * X ^ 4 * S ^ 3 - 80 * X ^ 3 * S ^ 3 + 8 * X ^ 2 * S ^ 3) * hA2' + (256 * X ^ 11 * S ^ 3 - 1728 * X ^ 10 * S ^ 3 + 4928 * X ^ 9 * S ^ 3 - 7536 * X ^ 8 * S ^ 3 + 6224 * X ^ 7 * S ^ 3 - 1840 * X ^ 6 * S ^ 3 - 1392 * X ^ 5 * S ^ 3 + 1712 * X ^ 4 * S ^ 3 - 784 * X ^ 3 * S ^ 3 + 176 * X ^ 2 * S ^ 3 - 16 * X * S ^ 3) * hA1' + (-256 * X ^ 10 * S ^ 3 + 1664 * X ^ 9 * S ^ 3 - 4576 * X ^ 8 * S ^ 3 + 6832 * X ^ 7 * S ^ 3 - 5824 * X ^ 6 * S ^ 3 + 2576 * X ^ 5 * S ^ 3 - 224 * X ^ 4 * S ^ 3 - 304 * X ^ 3 * S ^ 3 + 128 * X ^ 2 * S ^ 3 - 16 * X * S ^ 3) * hA0' + (64 * X ^ 13 * S ^ 2 - 512 * X ^ 12 * S ^ 2 + 1792 * X ^ 11 * S ^ 2 - 3568 * X ^ 10 * S ^ 2 + 4364 * X ^ 9 * S ^ 2 - 3220 * X ^ 8 * S ^ 2 + 1148 * X ^ 7 * S ^ 2 + 188 * X ^ 6 * S ^ 2 - 412 * X ^ 5 * S ^ 2 + 196 * X ^ 4 * S ^ 2 - 44 * X ^ 3 * S ^ 2 + 4 * X ^ 2 * S ^ 2) * hS2' + (256 * X ^ 14 - 64 * X ^ 13 * S * dS - 2048 * X ^ 13 + 512 * X ^ 12 * S * dS + 7168 * X ^ 12 + 96 * X ^ 11 * S ^ 2 - 1792 * X ^ 11 * S * dS - 14272 * X ^ 11 - 640 * X ^ 10 * S ^ 2 + 3568 * X ^ 10 * S * dS + 17456 * X ^ 10 + 1784 * X ^ 9 * S ^ 2 - 4364 * X ^ 9 * S * dS - 12880 * X ^ 9 - 2600 * X ^ 8 * S ^ 2 + 3220 * X ^ 8 * S * dS + 4592 * X ^ 8 + 1872 * X ^ 7 * S ^ 2 - 1148 * X ^ 7 * S * dS + 752 * X ^ 7 - 88 * X ^ 6 * S ^ 2 - 188 * X ^ 6 * S * dS - 1648 * X ^ 6 - 1040 * X ^ 5 * S ^ 2 + 412 * X ^ 5 * S * dS + 784 * X ^ 5 + 936 * X ^ 4 * S ^ 2 - 196 * X ^ 4 * S * dS - 176 * X ^ 4 - 400 * X ^ 3 * S ^ 2 + 44 * X ^ 3 * S * dS + 16 * X ^ 3 + 88 * X ^ 2 * S ^ 2 - 4 * X ^ 2 * S * dS - 8 * X * S ^ 2) * hS1' + (-512 * X ^ 13 + 4096 * X ^ 12 - 14464 * X ^ 11 - 192 * X ^ 10 * S ^ 2 + 29568 * X ^ 10 + 1312 * X ^ 9 * S ^ 2 - 38528 * X ^ 9 - 3872 * X ^ 8 * S ^ 2 + 33152 * X ^ 8 + 6432 * X ^ 7 * S ^ 2 - 18816 * X ^ 7 - 6560 * X ^ 6 * S ^ 2 + 6784 * X ^ 6 + 4192 * X ^ 5 * S ^ 2 - 1408 * X ^ 5 - 1632 * X ^ 4 * S ^ 2 + 128 * X ^ 4 + 352 * X ^ 3 * S ^ 2 - 32 * X ^ 2 * S ^ 2) * hS0'
  have hL : (C (-2 : ℚ) * (X * dA) + C (1 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (6 : ℚ) * A + C (-2 : ℚ) * (X * dA) + C (-2 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-2 : ℚ) * A + C (6 : ℚ) * (X * dA) + C (-3 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (-2 : ℚ) * A + C (14 : ℚ) * (X * dA) + C (8 : ℚ) * (X * (X * d2A))) + X ^ 4 * (C (-8 : ℚ) * A + C (-16 : ℚ) * (X * dA) + C (-4 : ℚ) * (X * (X * d2A))) = C (-2 : ℚ) * X ^ 1 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 4)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a191531

theorem OMA.solution : type_of% @OMA.S_oeis_a191531.main :=
  OMA.S_oeis_a191531.main_proof
