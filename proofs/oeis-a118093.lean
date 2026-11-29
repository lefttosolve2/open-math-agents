import OMAStatements.S_oeis_a118093

/-!
Proof of the conjectured recurrence for OEIS A118093.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a118093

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

theorem main_proof : ∀ n : ℕ, 6 ≤ n →
    (5 * (n : ℚ) ^ 2 - 17 * (n : ℚ)) * a n
      + (-75 * (n : ℚ) ^ 2 + 315 * (n : ℚ) - 240) * a (n - 1)
      + (240 * (n : ℚ) ^ 2 - 1236 * (n : ℚ) + 1680) * a (n - 2)
      + (320 * (n : ℚ) ^ 2 - 1568 * (n : ℚ) + 1920) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 8 - 56 * X - 64 * X ^ 2 with hDdef
  set A : ℚ⟦X⟧ := (1 - 7 * X + 4 * X ^ 2 + (-1 + 3 * X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 8 * X := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = 1 - 7 * X + 4 * X ^ 2 + (-1 + 3 * X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (-64 * X ^ 2 * A - 56 * X * A + 8 * A) = (4 * X ^ 2 + 3 * X * S - 7 * X - S + 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-8 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (-64 * X ^ 2 * dA - 56 * X * dA + 8 * dA) = (128 * X * A + 3 * X * dS + 8 * X + 56 * A + 3 * S - dS - 7) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (-64 * X ^ 2 * d2A - 56 * X * d2A + 8 * d2A) = (256 * X * dA + 3 * X * d2S + 128 * A + 112 * dA + 6 * dS - d2S + 8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((320 * X ^ 5 * d2A + 672 * X ^ 4 * dA + 240 * X ^ 4 * d2A + 96 * X ^ 3 * A - 36 * X ^ 3 * dA - 75 * X ^ 3 * d2A + 168 * X ^ 2 * A + 90 * X ^ 2 * dA + 5 * X ^ 2 * d2A - 12 * X * dA) - (-6 * X ^ 3)) = 0 := by
    rw [hDdef]
    linear_combination (10485760 * X ^ 9 * S ^ 3 + 26214400 * X ^ 8 * S ^ 3 + 16711680 * X ^ 7 * S ^ 3 - 2375680 * X ^ 6 * S ^ 3 - 2536960 * X ^ 5 * S ^ 3 + 744960 * X ^ 4 * S ^ 3 - 74240 * X ^ 3 * S ^ 3 + 2560 * X ^ 2 * S ^ 3) * hA2' + (-19922944 * X ^ 8 * S ^ 3 - 49152000 * X ^ 7 * S ^ 3 - 30031872 * X ^ 6 * S ^ 3 + 5773312 * X ^ 5 * S ^ 3 + 4829184 * X ^ 4 * S ^ 3 - 1572864 * X ^ 3 * S ^ 3 + 167936 * X ^ 2 * S ^ 3 - 6144 * X * S ^ 3) * hA1' + (22020096 * X ^ 7 * S ^ 3 + 57802752 * X ^ 6 * S ^ 3 + 42319872 * X ^ 5 * S ^ 3 + 301056 * X ^ 4 * S ^ 3 - 5289984 * X ^ 3 * S ^ 3 + 903168 * X ^ 2 * S ^ 3 - 43008 * X * S ^ 3) * hA0' + (15728640 * X ^ 10 * S ^ 2 + 34078720 * X ^ 9 * S ^ 2 + 11960320 * X ^ 8 * S ^ 2 - 11919360 * X ^ 7 * S ^ 2 - 2617600 * X ^ 6 * S ^ 2 + 2385920 * X ^ 5 * S ^ 2 - 483840 * X ^ 4 * S ^ 2 + 40960 * X ^ 3 * S ^ 2 - 1280 * X ^ 2 * S ^ 2) * hS2' + (-15728640 * X ^ 10 * S * dS + 62914560 * X ^ 10 + 1572864 * X ^ 9 * S ^ 2 - 34078720 * X ^ 9 * S * dS + 136314880 * X ^ 9 + 14876672 * X ^ 8 * S ^ 2 - 11960320 * X ^ 8 * S * dS + 47841280 * X ^ 8 + 29663232 * X ^ 7 * S ^ 2 + 11919360 * X ^ 7 * S * dS - 47677440 * X ^ 7 + 16548864 * X ^ 6 * S ^ 2 + 2617600 * X ^ 6 * S * dS - 10470400 * X ^ 6 - 3253760 * X ^ 5 * S ^ 2 - 2385920 * X ^ 5 * S * dS + 9543680 * X ^ 5 - 2539008 * X ^ 4 * S ^ 2 + 483840 * X ^ 4 * S * dS - 1935360 * X ^ 4 + 815616 * X ^ 3 * S ^ 2 - 40960 * X ^ 3 * S * dS + 163840 * X ^ 3 - 85504 * X ^ 2 * S ^ 2 + 1280 * X ^ 2 * S * dS - 5120 * X ^ 2 + 3072 * X * S ^ 2) * hS1' + (-62914560 * X ^ 9 + 6291456 * X ^ 8 * S ^ 2 - 144179200 * X ^ 8 + 3932160 * X ^ 7 * S ^ 2 - 65863680 * X ^ 7 - 20938752 * X ^ 6 * S ^ 2 + 39444480 * X ^ 6 - 24096768 * X ^ 5 * S ^ 2 + 15400960 * X ^ 5 - 1683456 * X ^ 4 * S ^ 2 - 7618560 * X ^ 4 + 3280896 * X ^ 3 * S ^ 2 + 983040 * X ^ 3 - 528384 * X ^ 2 * S ^ 2 - 40960 * X ^ 2 + 24576 * X * S ^ 2) * hS0'
  have hL : (C (-12 : ℚ) * (X * dA) + C (5 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (90 : ℚ) * (X * dA) + C (-75 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (168 : ℚ) * A + C (-36 : ℚ) * (X * dA) + C (240 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (96 : ℚ) * A + C (672 : ℚ) * (X * dA) + C (320 : ℚ) * (X * (X * d2A))) = C (-6 : ℚ) * X ^ 3 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 6)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a118093

theorem OMA.solution : type_of% @OMA.S_oeis_a118093.main :=
  OMA.S_oeis_a118093.main_proof
