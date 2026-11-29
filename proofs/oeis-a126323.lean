import OMAStatements.S_oeis_a126323

open PowerSeries

namespace OMA.Proof_oeis_a126323

open OMA.S_oeis_a126323

private lemma hasSubst_R_sub_one : HasSubst (R - 1) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [R]

private lemma S_mul_S : S * S = R := by
  have hsub := hasSubst_R_sub_one
  have h12 : (1 / 2 : ℚ) + (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
  have h1c : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]
    rfl
  calc
    S * S = ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)) *
        ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)) := rfl
    _ = ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) *
        (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))).subst (R - 1) := by
      rw [← subst_mul hsub]
    _ = (PowerSeries.binomialSeries ℚ ((1 / 2 : ℚ) + (1 / 2 : ℚ))).subst (R - 1) := by
      rw [binomialSeries_add]
    _ = ((1 + X : PowerSeries ℚ) ^ 1).subst (R - 1) := by
      rw [h12, binomialSeries_nat]
    _ = (1 + X : PowerSeries ℚ).subst (R - 1) := by
      rw [pow_one]
    _ = (1 : PowerSeries ℚ).subst (R - 1) + X.subst (R - 1) := by
      rw [subst_add hsub]
    _ = 1 + (R - 1) := by
      rw [h1c, subst_X hsub]
    _ = R := by ring

private lemma constantCoeff_S : constantCoeff S = 1 := by
  have hsub := hasSubst_R_sub_one
  have h0 : constantCoeff (R - 1) = 0 := by simp [R]
  rw [S, ← coeff_zero_eq_constantCoeff, coeff_subst' hsub, finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff, map_pow, h0, zero_pow hd, smul_zero]

private lemma S_mul_S_inv : S * S⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel S (by rw [constantCoeff_S]; norm_num)

private lemma S_inv_mul_S : S⁻¹ * S = 1 :=
  PowerSeries.inv_mul_cancel S (by rw [constantCoeff_S]; norm_num)

private lemma R_mul_deriv_S_inv :
    R * d⁄dX ℚ S⁻¹ = (3 - 5 * X) * S⁻¹ := by
  have hleib : d⁄dX ℚ (S * S) = S • d⁄dX ℚ S + S • d⁄dX ℚ S :=
    (d⁄dX ℚ).leibniz S S
  have hdR : d⁄dX ℚ R = -6 + 10 * X := by
    have hR : R = 1 - C (6 : ℚ) * X + C (5 : ℚ) * X ^ 2 := by
      simp only [R, map_ofNat]
    have h6 : d⁄dX ℚ (C (6 : ℚ) * X) = 6 := by
      rw [(d⁄dX ℚ).leibniz, derivative_C, derivative_X]
      simp [smul_eq_mul, map_ofNat]
    have h5 : d⁄dX ℚ (C (5 : ℚ) * X ^ 2) = 10 * X := by
      rw [(d⁄dX ℚ).leibniz, derivative_C, derivative_pow]
      simp [smul_eq_mul, map_ofNat]
      ring
    rw [hR, map_add, map_sub, derivative_one, h6, h5]
    ring
  have hSdS : S * d⁄dX ℚ S = -3 + 5 * X := by
    have h2 : (2 : ℚ) • (S * d⁄dX ℚ S) = (2 : ℚ) • (-3 + 5 * X) := by
      have h1 : d⁄dX ℚ (S * S) = d⁄dX ℚ R := congrArg (d⁄dX ℚ) S_mul_S
      rw [hleib, hdR] at h1
      have hsmul : S • d⁄dX ℚ S = S * d⁄dX ℚ S := rfl
      rw [hsmul] at h1
      calc
        (2 : ℚ) • (S * d⁄dX ℚ S) = S * d⁄dX ℚ S + S * d⁄dX ℚ S := by
          rw [two_smul]
        _ = -6 + 10 * X := h1
        _ = (2 : ℚ) • (-3 + 5 * X) := by
          rw [smul_eq_C_mul, map_ofNat]
          ring
    exact smul_right_injective (PowerSeries ℚ) (by norm_num : (2 : ℚ) ≠ 0) h2
  rw [PowerSeries.derivative_inv' S, ← S_mul_S]
  calc
    (S * S) * (-S⁻¹ ^ 2 * d⁄dX ℚ S) = -((S * S⁻¹) * (S * d⁄dX ℚ S) * S⁻¹) := by ring
    _ = -(1 * (-3 + 5 * X) * S⁻¹) := by rw [S_mul_S_inv, hSdS]
    _ = (3 - 5 * X) * S⁻¹ := by ring

private noncomputable def b (m : ℕ) : ℚ := coeff m S⁻¹

private lemma b_zero : b 0 = 1 := by
  simp [b, coeff_zero_eq_constantCoeff, constantCoeff_S]

private lemma b_one : b 1 = 3 := by
  have h := congrArg (coeff 0) R_mul_deriv_S_inv
  have hL : coeff 0 (R * d⁄dX ℚ S⁻¹) = b 1 := by
    have hR : R * d⁄dX ℚ S⁻¹ =
        d⁄dX ℚ S⁻¹ - C 6 * (X * d⁄dX ℚ S⁻¹) + C 5 * (X * (X * d⁄dX ℚ S⁻¹)) := by
      simp only [R, map_ofNat]; ring
    have hX0 : ∀ f : PowerSeries ℚ, coeff 0 (X * f) = 0 := fun f => by
      rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
    rw [hR, map_add, map_sub, coeff_C_mul, coeff_C_mul, hX0, hX0, coeff_derivative]
    simp only [b, Nat.cast_zero, zero_add, mul_one, mul_zero, sub_zero, add_zero]
  have hR : coeff 0 ((3 - 5 * X) * S⁻¹) = 3 * b 0 := by
    have h3 : (3 - 5 * X) * S⁻¹ = C 3 * S⁻¹ - C 5 * (X * S⁻¹) := by
      simp only [map_ofNat]; ring
    have hX0 : coeff 0 (X * S⁻¹) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
    rw [h3, map_sub, coeff_C_mul, coeff_C_mul, hX0]
    simp only [b, mul_zero, sub_zero]
  rw [hL, hR, b_zero] at h
  linarith

private lemma b_rec (j : ℕ) :
    ((j : ℚ) + 2) * b (j + 2) =
      (6 * ((j : ℚ) + 2) - 3) * b (j + 1) - 5 * ((j : ℚ) + 1) * b j := by
  have h := congrArg (coeff (j + 1)) R_mul_deriv_S_inv
  have hL : coeff (j + 1) (R * d⁄dX ℚ S⁻¹) =
      ((j : ℚ) + 2) * b (j + 2) - 6 * ((j : ℚ) + 1) * b (j + 1) + 5 * (j : ℚ) * b j := by
    have h1 : R * d⁄dX ℚ S⁻¹ =
        d⁄dX ℚ S⁻¹ - C 6 * (X * d⁄dX ℚ S⁻¹) + C 5 * (X * (X * d⁄dX ℚ S⁻¹)) := by
      simp only [R, map_ofNat]; ring
    rw [h1, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_derivative]
    cases j with
    | zero =>
      have hX0 : coeff 0 (X * d⁄dX ℚ S⁻¹) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      rw [hX0]
      simp only [coeff_derivative, b, Nat.cast_zero, zero_add, mul_zero, add_zero]
      ring
    | succ m =>
      rw [coeff_succ_X_mul]
      simp only [coeff_derivative, b]
      push_cast
      ring
  have hR : coeff (j + 1) ((3 - 5 * X) * S⁻¹) = 3 * b (j + 1) - 5 * b j := by
    have h1 : (3 - 5 * X) * S⁻¹ = C 3 * S⁻¹ - C 5 * (X * S⁻¹) := by
      simp only [map_ofNat]; ring
    rw [h1]
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, b]
  rw [hL, hR] at h
  linarith

private lemma gf_decomp :
    (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 +
        (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S) *
        (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ)⁻¹ =
      (-1 + C (15 / 2 : ℚ) * X - C 18 * X ^ 2 + C (27 / 2 : ℚ) * X ^ 3) +
        (C (1 / 2 : ℚ) * (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4)) * S⁻¹ := by
  have hD_nz : constantCoeff (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    rw [map_add, map_sub, map_mul, map_mul, map_pow, constantCoeff_X, map_ofNat]
    norm_num
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hD_nz]
  have hC15 : C (15 / 2 : ℚ) * (2 : PowerSeries ℚ) = 15 := by
    rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul, show (15 / 2 : ℚ) * 2 = 15 by norm_num, map_ofNat]
  have hC27 : C (27 / 2 : ℚ) * (2 : PowerSeries ℚ) = 27 := by
    rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul, show (27 / 2 : ℚ) * 2 = 27 by norm_num, map_ofNat]
  have hChalf : C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
    rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul]
    norm_num
  have h1 : (-1 + C (15 / 2 : ℚ) * X - C 18 * X ^ 2 + C (27 / 2 : ℚ) * X ^ 3) *
      (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) =
      -2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 := by
    calc
      (-1 + C (15 / 2 : ℚ) * X - C 18 * X ^ 2 + C (27 / 2 : ℚ) * X ^ 3) *
          (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) =
          (-2 + (C (15 / 2 : ℚ) * 2) * X - 36 * X ^ 2 + (C (27 / 2 : ℚ) * 2) * X ^ 3) *
            (1 - 6 * X + 5 * X ^ 2) := by
        simp only [map_ofNat]; ring
      _ = (-2 + 15 * X - 36 * X ^ 2 + 27 * X ^ 3) * (1 - 6 * X + 5 * X ^ 2) := by
        rw [hC15, hC27]
      _ = -2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 := by ring
  have h2 : (C (1 / 2 : ℚ) * (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4)) * S⁻¹ *
      (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) =
      (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S := by
    have h2R : (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) = 2 * R := by
      simp only [R]; ring
    calc
      (C (1 / 2 : ℚ) * (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4)) * S⁻¹ *
          (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) =
          (C (1 / 2 : ℚ) * 2) * (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) *
            (S⁻¹ * R) := by
        rw [h2R]; ring
      _ = (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * (S⁻¹ * (S * S)) := by
        rw [hChalf, one_mul, S_mul_S]
      _ = (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * ((S⁻¹ * S) * S) := by ring
      _ = (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S := by
        rw [S_inv_mul_S, one_mul]
  rw [add_mul, h1, h2]

private lemma a_eq_hom (j : ℕ) :
    a (j + 2) = (1 / 2 : ℚ) *
      (2 * b (j + 4) - 21 * b (j + 3) + 77 * b (j + 2) - 111 * b (j + 1) + 45 * b j) := by
  have ha : a (j + 2) = coeff (j + 4)
      ((-1 + C (15 / 2 : ℚ) * X - C 18 * X ^ 2 + C (27 / 2 : ℚ) * X ^ 3) +
        (C (1 / 2 : ℚ) * (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4)) * S⁻¹) := by
    rw [a, gf_decomp]
  have hpoly : coeff (j + 4)
      (-1 + C (15 / 2 : ℚ) * X - C 18 * X ^ 2 + C (27 / 2 : ℚ) * X ^ 3) = 0 := by
    have h0 : (-1 + C (15 / 2 : ℚ) * X - C 18 * X ^ 2 + C (27 / 2 : ℚ) * X ^ 3) =
        C (-1 : ℚ) + C (15 / 2 : ℚ) * X - C (18 : ℚ) * X ^ 2 + C (27 / 2 : ℚ) * X ^ 3 := by
      simp
    rw [h0]
    simp only [map_add, map_sub, coeff_C_mul, coeff_X, coeff_X_pow]
    have hc : coeff (j + 4) (C (-1 : ℚ)) = 0 := coeff_C_of_ne_zero (by omega)
    rw [hc]
    simp [show j + 4 ≠ 1 by omega, show j + 4 ≠ 2 by omega, show j + 4 ≠ 3 by omega]
  have hser : coeff (j + 4)
      ((C (1 / 2 : ℚ) * (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4)) * S⁻¹) =
      (1 / 2 : ℚ) *
        (2 * b (j + 4) - 21 * b (j + 3) + 77 * b (j + 2) - 111 * b (j + 1) + 45 * b j) := by
    have hrew : (C (1 / 2 : ℚ) * (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4)) * S⁻¹ =
        C (1 / 2 : ℚ) * (C 2 * S⁻¹ - C 21 * (X * S⁻¹) + C 77 * (X * (X * S⁻¹)) -
          C 111 * (X * (X * (X * S⁻¹))) + C 45 * (X * (X * (X * (X * S⁻¹))))) := by
      simp only [map_ofNat]; ring
    rw [hrew]
    simp only [coeff_C_mul, map_add, map_sub, coeff_succ_X_mul, b]
  rw [ha, map_add, hpoly, zero_add, hser]

private lemma b_vals :
    b 2 = 11 ∧ b 3 = 45 ∧ b 4 = 195 ∧ b 5 = 873 ∧ b 6 = 3989 := by
  have hb2 := b_rec 0
  rw [b_one, b_zero] at hb2
  norm_num at hb2
  have hb2' : b 2 = 11 := by linarith
  have hb3 := b_rec 1
  rw [hb2', b_one] at hb3
  norm_num at hb3
  have hb3' : b 3 = 45 := by linarith
  have hb4 := b_rec 2
  rw [hb3', hb2'] at hb4
  norm_num at hb4
  have hb4' : b 4 = 195 := by linarith
  have hb5 := b_rec 3
  rw [hb4', hb3'] at hb5
  norm_num at hb5
  have hb5' : b 5 = 873 := by linarith
  have hb6 := b_rec 4
  rw [hb5', hb4'] at hb6
  norm_num at hb6
  have hb6' : b 6 = 3989 := by linarith
  exact ⟨hb2', hb3', hb4', hb5', hb6'⟩

private lemma b_step (j : ℕ) :
    b (j + 2) =
      ((6 * ((j : ℚ) + 2) - 3) * b (j + 1) - 5 * ((j : ℚ) + 1) * b j) / ((j : ℚ) + 2) := by
  have h := b_rec j
  have hne : (j : ℚ) + 2 ≠ 0 := by positivity
  field_simp
  linarith

private lemma main_four :
    (-1176 * (4 : ℚ) ^ 3 - 352487 * (4 : ℚ) ^ 2 + 1394745 * (4 : ℚ) + 4190030) * a 4
      + (-1176 * (4 : ℚ) ^ 3 + 3331731 * (4 : ℚ) ^ 2 - 18691638 * (4 : ℚ) - 3694740) * a 3
      + (43512 * (4 : ℚ) ^ 3 - 9103273 * (4 : ℚ) ^ 2 + 68264245 * (4 : ℚ) - 103131090) * a 2
      + (-41160 * (4 : ℚ) ^ 3 + 6142845 * (4 : ℚ) ^ 2 - 52677180 * (4 : ℚ) + 115057440) * a 1
      = 0 := by
  obtain ⟨hb2, hb3, hb4, hb5, hb6⟩ := b_vals
  have ha2 : a 2 = 2 := by
    have h := a_eq_hom 0
    rw [b_zero, b_one, hb2, hb3, hb4] at h
    norm_num at h
    exact h
  have ha3 : a 3 = 15 := by
    have h := a_eq_hom 1
    rw [b_one, hb2, hb3, hb4, hb5] at h
    norm_num at h
    exact h
  have ha4 : a 4 = 80 := by
    have h := a_eq_hom 2
    rw [hb2, hb3, hb4, hb5, hb6] at h
    norm_num at h
    exact h
  rw [ha4, ha3, ha2]
  norm_num

private lemma main_succ (k : ℕ) :
    (-1176 * ((k + 5 : ℕ) : ℚ) ^ 3 - 352487 * ((k + 5 : ℕ) : ℚ) ^ 2 +
        1394745 * ((k + 5 : ℕ) : ℚ) + 4190030) * a (k + 5)
      + (-1176 * ((k + 5 : ℕ) : ℚ) ^ 3 + 3331731 * ((k + 5 : ℕ) : ℚ) ^ 2 -
        18691638 * ((k + 5 : ℕ) : ℚ) - 3694740) * a (k + 4)
      + (43512 * ((k + 5 : ℕ) : ℚ) ^ 3 - 9103273 * ((k + 5 : ℕ) : ℚ) ^ 2 +
        68264245 * ((k + 5 : ℕ) : ℚ) - 103131090) * a (k + 3)
      + (-41160 * ((k + 5 : ℕ) : ℚ) ^ 3 + 6142845 * ((k + 5 : ℕ) : ℚ) ^ 2 -
        52677180 * ((k + 5 : ℕ) : ℚ) + 115057440) * a (k + 2) = 0 := by
  rw [a_eq_hom (k + 3), a_eq_hom (k + 2), a_eq_hom (k + 1), a_eq_hom k]
  have hs7 : b (k + 7) =
      ((6 * (((k + 5 : ℕ) : ℚ) + 2) - 3) * b (k + 6) -
        5 * (((k + 5 : ℕ) : ℚ) + 1) * b (k + 5)) / (((k + 5 : ℕ) : ℚ) + 2) := by
    simpa [Nat.cast_add, add_assoc] using b_step (k + 5)
  have hs6 : b (k + 6) =
      ((6 * (((k + 4 : ℕ) : ℚ) + 2) - 3) * b (k + 5) -
        5 * (((k + 4 : ℕ) : ℚ) + 1) * b (k + 4)) / (((k + 4 : ℕ) : ℚ) + 2) := by
    simpa [Nat.cast_add, add_assoc] using b_step (k + 4)
  have hs5 : b (k + 5) =
      ((6 * (((k + 3 : ℕ) : ℚ) + 2) - 3) * b (k + 4) -
        5 * (((k + 3 : ℕ) : ℚ) + 1) * b (k + 3)) / (((k + 3 : ℕ) : ℚ) + 2) := by
    simpa [Nat.cast_add, add_assoc] using b_step (k + 3)
  have hs4 : b (k + 4) =
      ((6 * (((k + 2 : ℕ) : ℚ) + 2) - 3) * b (k + 3) -
        5 * (((k + 2 : ℕ) : ℚ) + 1) * b (k + 2)) / (((k + 2 : ℕ) : ℚ) + 2) := by
    simpa [Nat.cast_add, add_assoc] using b_step (k + 2)
  have hs3 : b (k + 3) =
      ((6 * (((k + 1 : ℕ) : ℚ) + 2) - 3) * b (k + 2) -
        5 * (((k + 1 : ℕ) : ℚ) + 1) * b (k + 1)) / (((k + 1 : ℕ) : ℚ) + 2) := by
    simpa [Nat.cast_add, add_assoc] using b_step (k + 1)
  have hs2 : b (k + 2) =
      ((6 * ((k : ℚ) + 2) - 3) * b (k + 1) - 5 * ((k : ℚ) + 1) * b k) / ((k : ℚ) + 2) :=
    b_step k
  rw [hs7, hs6, hs5, hs4, hs3, hs2]
  push_cast
  have h2 : (k : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℚ) + 3 ≠ 0 := by positivity
  have h4 : (k : ℚ) + 4 ≠ 0 := by positivity
  have h5 : (k : ℚ) + 5 ≠ 0 := by positivity
  have h6 : (k : ℚ) + 6 ≠ 0 := by positivity
  have h7 : (k : ℚ) + 7 ≠ 0 := by positivity
  field_simp
  ring

private theorem solution_main : ∀ n : ℕ, 4 ≤ n →
    (-1176 * (n : ℚ) ^ 3 - 352487 * (n : ℚ) ^ 2 + 1394745 * (n : ℚ) + 4190030) * a n
      + (-1176 * (n : ℚ) ^ 3 + 3331731 * (n : ℚ) ^ 2 - 18691638 * (n : ℚ) - 3694740) * a (n - 1)
      + (43512 * (n : ℚ) ^ 3 - 9103273 * (n : ℚ) ^ 2 + 68264245 * (n : ℚ) - 103131090) * a (n - 2)
      + (-41160 * (n : ℚ) ^ 3 + 6142845 * (n : ℚ) ^ 2 - 52677180 * (n : ℚ) + 115057440) * a (n - 3) = 0 := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact main_four
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
    have h1 : k + 5 - 1 = k + 4 := by omega
    have h2 : k + 5 - 2 = k + 3 := by omega
    have h3 : k + 5 - 3 = k + 2 := by omega
    rw [h1, h2, h3]
    exact main_succ k

end OMA.Proof_oeis_a126323

theorem OMA.solution : type_of% @OMA.S_oeis_a126323.main :=
  OMA.Proof_oeis_a126323.solution_main
