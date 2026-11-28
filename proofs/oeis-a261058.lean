import OMAStatements.S_oeis_a261058

/-! The g.f. H satisfies 2*(1 - x^2)*H = F - 1 with F = 1/S and S^2 = 1 - 4x + 4x^3, so it satisfies a
first order linear differential equation with polynomial coefficients. Mathar's recurrence is the
coefficient of x^n (n >= 7) of (1 + 5x)/4 times that equation. The helper lemmas
`series_ofNat_ne_zero` and `coeff_X_derivative` follow the merged proof of A071717. -/

open PowerSeries

namespace A261058Aux

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem series_ofNat_ne_zero (k : ℕ) [k.AtLeastTwo] (hk : (ofNat(k) : ℚ) ≠ 0) :
    (ofNat(k) : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have hz := congrArg (constantCoeff (R := ℚ)) h
  rw [map_ofNat, map_zero] at hz
  exact hk hz

theorem coeff_X_derivative (G : ℚ⟦X⟧) (k : ℕ) :
    coeff k (X * derivative ℚ G) = (k : ℚ) * coeff k G := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, mul_comm]
    simp only [Nat.cast_add, Nat.cast_one]

theorem tX (i k : ℕ) (G : ℚ⟦X⟧) :
    coeff (k + i) (X ^ i * (X * derivative ℚ G)) = (k : ℚ) * coeff k G := by
  rw [coeff_X_pow_mul, coeff_X_derivative]

theorem sX (i k : ℕ) (G : ℚ⟦X⟧) : coeff (k + i) (X ^ i * G) = coeff k G :=
  coeff_X_pow_mul _ _ _

end A261058Aux

open A261058Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a261058.main := by
  intro S F g H hS _ hFS hg hH n hn
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := dnum 2
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := dnum 4
  have hK : 2 * (1 - X ^ 2) * H = F - 1 := by
    rw [hH]
    linear_combination F * hg - hFS
  have e1 : derivative ℚ (S * S) = 2 * S * derivative ℚ S := by
    rw [Derivation.leibniz, smul_eq_mul]
    ring
  have e2 : derivative ℚ (1 - 4 * X + 4 * (X * X * X) : ℚ⟦X⟧) = -4 + 12 * X ^ 2 := by
    simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, derivative_X,
      Derivation.map_one_eq_zero, d2, d4]
    ring
  have hS' : S * S = 1 - 4 * X + 4 * (X * X * X) := by linear_combination hS
  have dS : 2 * S * derivative ℚ S = -4 + 12 * X ^ 2 := by rw [← e1, ← e2, hS']
  have dFS : F * derivative ℚ S + S * derivative ℚ F = 0 := by
    have h := congrArg (derivative ℚ) hFS
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
    exact h
  have dK : 2 * (1 - X ^ 2) * derivative ℚ H - 4 * X * H = derivative ℚ F := by
    have h := congrArg (derivative ℚ) (show 2 * (1 - X * X) * H = F - 1 by linear_combination hK)
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, derivative_X,
      Derivation.map_one_eq_zero, d2, d4] at h
    linear_combination h
  have T : 4 * (1 - 4 * X + 4 * X ^ 3) * (1 - X ^ 2) * derivative ℚ H +
      (2 * (-4 + 12 * X ^ 2) * (1 - X ^ 2) - 8 * X * (1 - 4 * X + 4 * X ^ 3)) * H +
      (-4 + 12 * X ^ 2) = 0 := by
    linear_combination (2 * (1 - 4 * X + 4 * X ^ 3)) * dK + (-4 + 12 * X ^ 2) * hK -
      (2 * derivative ℚ F) * hS - F * dS + (2 * S) * dFS
  have hfinC : C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ H)) +
      C (1 : ℚ) * (X ^ 1 * (X * derivative ℚ H)) +
      C (-21 : ℚ) * (X ^ 2 * (X * derivative ℚ H)) +
      C (3 : ℚ) * (X ^ 3 * (X * derivative ℚ H)) +
      C (40 : ℚ) * (X ^ 4 * (X * derivative ℚ H)) +
      C (-4 : ℚ) * (X ^ 5 * (X * derivative ℚ H)) +
      C (-20 : ℚ) * (X ^ 6 * (X * derivative ℚ H)) +
      C (-2 : ℚ) * (X ^ 1 * H) +
      C (-12 : ℚ) * (X ^ 2 * H) +
      C (6 : ℚ) * (X ^ 3 * H) +
      C (80 : ℚ) * (X ^ 4 * H) +
      C (-14 : ℚ) * (X ^ 5 * H) +
      C (-70 : ℚ) * (X ^ 6 * H) =
      C (1 : ℚ) * X ^ 1 + C (5 : ℚ) * X ^ 2 + C (-3 : ℚ) * X ^ 3 + C (-15 : ℚ) * X ^ 4 := by
    apply mul_left_cancel₀ (series_ofNat_ne_zero 4 (by norm_num))
    simp only [map_neg, map_one, map_ofNat]
    linear_combination (X * (1 + 5 * X)) * T
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h := congrArg (coeff (m + 7)) hfinC
  simp only [map_add, coeff_C_mul] at h
  have t0 : coeff (m + 7) (X ^ 0 * (X * derivative ℚ H)) = ((m : ℚ) + 7) * coeff (m + 7) H := by
    have e := tX 0 (m + 7) H
    simp only [Nat.add_zero] at e
    rw [e]; push_cast; ring
  have t1 : coeff (m + 7) (X ^ 1 * (X * derivative ℚ H)) = ((m : ℚ) + 6) * coeff (m + 6) H := by
    rw [show m + 7 = (m + 6) + 1 by omega, tX]; push_cast; ring
  have t2 : coeff (m + 7) (X ^ 2 * (X * derivative ℚ H)) = ((m : ℚ) + 5) * coeff (m + 5) H := by
    rw [show m + 7 = (m + 5) + 2 by omega, tX]; push_cast; ring
  have t3 : coeff (m + 7) (X ^ 3 * (X * derivative ℚ H)) = ((m : ℚ) + 4) * coeff (m + 4) H := by
    rw [show m + 7 = (m + 4) + 3 by omega, tX]; push_cast; ring
  have t4 : coeff (m + 7) (X ^ 4 * (X * derivative ℚ H)) = ((m : ℚ) + 3) * coeff (m + 3) H := by
    rw [show m + 7 = (m + 3) + 4 by omega, tX]; push_cast; ring
  have t5 : coeff (m + 7) (X ^ 5 * (X * derivative ℚ H)) = ((m : ℚ) + 2) * coeff (m + 2) H := by
    rw [show m + 7 = (m + 2) + 5 by omega, tX]; push_cast; ring
  have t6 : coeff (m + 7) (X ^ 6 * (X * derivative ℚ H)) = ((m : ℚ) + 1) * coeff (m + 1) H := by
    rw [show m + 7 = (m + 1) + 6 by omega, tX]; push_cast; ring
  have s1 : coeff (m + 7) (X ^ 1 * H) = coeff (m + 6) H := by
    rw [show m + 7 = (m + 6) + 1 by omega, sX]
  have s2 : coeff (m + 7) (X ^ 2 * H) = coeff (m + 5) H := by
    rw [show m + 7 = (m + 5) + 2 by omega, sX]
  have s3 : coeff (m + 7) (X ^ 3 * H) = coeff (m + 4) H := by
    rw [show m + 7 = (m + 4) + 3 by omega, sX]
  have s4 : coeff (m + 7) (X ^ 4 * H) = coeff (m + 3) H := by
    rw [show m + 7 = (m + 3) + 4 by omega, sX]
  have s5 : coeff (m + 7) (X ^ 5 * H) = coeff (m + 2) H := by
    rw [show m + 7 = (m + 2) + 5 by omega, sX]
  have s6 : coeff (m + 7) (X ^ 6 * H) = coeff (m + 1) H := by
    rw [show m + 7 = (m + 1) + 6 by omega, sX]
  have r1 : coeff (m + 7) (X ^ 1 : ℚ⟦X⟧) = 0 := by rw [coeff_X_pow, if_neg (by omega)]
  have r2 : coeff (m + 7) (X ^ 2 : ℚ⟦X⟧) = 0 := by rw [coeff_X_pow, if_neg (by omega)]
  have r3 : coeff (m + 7) (X ^ 3 : ℚ⟦X⟧) = 0 := by rw [coeff_X_pow, if_neg (by omega)]
  have r4 : coeff (m + 7) (X ^ 4 : ℚ⟦X⟧) = 0 := by rw [coeff_X_pow, if_neg (by omega)]
  rw [t0, t1, t2, t3, t4, t5, t6, s1, s2, s3, s4, s5, s6, r1, r2, r3, r4] at h
  rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
  push_cast
  linear_combination h
