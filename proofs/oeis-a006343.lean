import OMAStatements.S_oeis_a006343

namespace A006343Aux
open PowerSeries

lemma dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ n

lemma cX0 (k n : ℕ) (hk : k ≤ n) (f : ℚ⟦X⟧) : coeff n (X ^ k * f) = coeff (n - k) f := by
  rw [coeff_X_pow_mul', if_pos hk]

lemma cX1 (k n : ℕ) (hk : k ≤ n + 1) (f : ℚ⟦X⟧) :
    coeff n (X ^ k * derivative ℚ f) = ((n : ℚ) + 1 - k) * coeff (n + 1 - k) f := by
  rw [coeff_X_pow_mul']; split_ifs with h
  · rw [coeff_derivative, show n - k + 1 = n + 1 - k by omega]; push_cast [Nat.cast_sub h]; ring
  · have : k = n + 1 := by omega
    subst this; simp [show (n : ℚ) + 1 - ((n + 1 : ℕ) : ℚ) = 0 by push_cast; ring]

lemma cX2 (k n : ℕ) (hk : k ≤ n + 2) (f : ℚ⟦X⟧) :
    coeff n (X ^ k * derivative ℚ (derivative ℚ f)) = ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) * coeff (n + 2 - k) f := by
  rw [coeff_X_pow_mul']; split_ifs with h
  · rw [coeff_derivative, coeff_derivative, show n - k + 1 + 1 = n + 2 - k by omega]; push_cast [Nat.cast_sub h]; ring
  · have : ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) = 0 := by
      rcases (by omega : k = n + 1 ∨ k = n + 2) with rfl | rfl <;> (push_cast; ring)
    rw [this, zero_mul]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem key (G : ℚ⟦X⟧)
    (hP : (1) + (-2 + X)*G + (1 - X)*G^2 + (X^3)*G^3 = 0) :
    C (-1 : ℚ) * (X ^ 2 * derivative ℚ (derivative ℚ G)) +
      C (11) * (X ^ 3 * derivative ℚ (derivative ℚ G)) +
      C (-37) * (X ^ 4 * derivative ℚ (derivative ℚ G)) +
      C (29) * (X ^ 5 * derivative ℚ (derivative ℚ G)) +
      C (61) * (X ^ 6 * derivative ℚ (derivative ℚ G)) +
      C (-155) * (X ^ 7 * derivative ℚ (derivative ℚ G)) +
      C (-3 : ℚ) * (X ^ 1 * derivative ℚ G) +
      C (31) * (X ^ 2 * derivative ℚ G) +
      C (-103) * (X ^ 3 * derivative ℚ G) +
      C (78) * (X ^ 4 * derivative ℚ G) +
      C (260) * (X ^ 5 * derivative ℚ G) +
      C (-620) * (X ^ 6 * derivative ℚ G) +
      C (3 : ℚ) * (X ^ 0 * G) +
      C (-36) * (X ^ 1 * G) +
      C (103) * (X ^ 2 * G) +
      C (-36) * (X ^ 3 * G) +
      C (138) * (X ^ 4 * G) +
      C (-310) * (X ^ 5 * G) = C (3 : ℚ) * X ^ 0 + C (-36) * X ^ 1 + C (98) * X ^ 2 := by
  set D1 := derivative ℚ G; set D2 := derivative ℚ D1
  let Px : ℚ⟦X⟧ := (1)*G + (-1)*G^2 + (3*X^2)*G^3
  let Py : ℚ⟦X⟧ := (-2 + X) + (2 - 2*X)*G + (3*X^3)*G^2
  let Pxx : ℚ⟦X⟧ := (6*X)*G^3
  let Pxy : ℚ⟦X⟧ := (1) + (-2)*G + (9*X^2)*G^2
  let Pyy : ℚ⟦X⟧ := (2 - 2*X) + (6*X^3)*G
  have hd1 : Px + Py * D1 = 0 := by
    have h := congrArg (derivative ℚ) hP
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 2] at h
    dsimp [Px, Py]; change _ = (0 : ℚ⟦X⟧) at h; linear_combination h
  have hd2 : Pxx + 2 * Pxy * D1 + Pyy * D1 ^ 2 + Py * D2 = 0 := by
    have h := congrArg (derivative ℚ) hd1
    dsimp [Px, Py] at h
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 2, dnum 3] at h
    dsimp [Pxx, Pxy, Pyy, Py]; change _ = (0 : ℚ⟦X⟧) at h; linear_combination h
  let P2 := -(Pxx * Py ^ 2 - 2 * Pxy * Px * Py + Pyy * Px ^ 2)
  have hD1 : Py * D1 = -Px := by linear_combination hd1
  have hD2 : Py ^ 3 * D2 = P2 := by dsimp [P2]; linear_combination Py ^ 2 * hd2 - (2 * Pxy * Py + Pyy * (Py * D1 - Px)) * hd1
  have hfull : Py ^ 3 * (((-X^2 + 11*X^3 - 37*X^4 + 29*X^5 + 61*X^6 - 155*X^7)) * D2 + ((-3*X + 31*X^2 - 103*X^3 + 78*X^4 + 260*X^5 - 620*X^6)) * D1 + ((3 - 36*X + 103*X^2 - 36*X^3 + 138*X^4 - 310*X^5)) * G - ((3 - 36*X + 98*X^2))) = 0 := by
    have h : Py ^ 3 * (((-X^2 + 11*X^3 - 37*X^4 + 29*X^5 + 61*X^6 - 155*X^7)) * D2 + ((-3*X + 31*X^2 - 103*X^3 + 78*X^4 + 260*X^5 - 620*X^6)) * D1 + ((3 - 36*X + 103*X^2 - 36*X^3 + 138*X^4 - 310*X^5)) * G - ((3 - 36*X + 98*X^2))) =
        ((-X^2 + 11*X^3 - 37*X^4 + 29*X^5 + 61*X^6 - 155*X^7)) * (Py ^ 3 * D2) + ((-3*X + 31*X^2 - 103*X^3 + 78*X^4 + 260*X^5 - 620*X^6)) * Py ^ 2 * (Py * D1) + (((3 - 36*X + 103*X^2 - 36*X^3 + 138*X^4 - 310*X^5)) * G - ((3 - 36*X + 98*X^2))) * Py ^ 3 := by ring
    rw [h, hD2, hD1]
    dsimp [P2, Px, Py, Pxx, Pxy, Pyy]
    linear_combination ((24 - 324*X + 1234*X^2 - 1395*X^3 + 624*X^4 - 98*X^5) + (-48 + 672*X - 2784*X^2 + 4014*X^3 - 3288*X^4 + 3408*X^5 - 1230*X^6)*G + (24 - 348*X + 1554*X^2 - 2802*X^3 + 4410*X^4 - 8904*X^5 + 6534*X^6 - 1218*X^7)*G^2 + (144*X^3 - 1764*X^4 + 6372*X^5 - 6768*X^6 + 2016*X^7)*G^3 + (108*X^6 - 1215*X^7 + 3564*X^8 - 1512*X^9)*G^4) * hP
  have hres : ((18 - 45 * X + 36 * X ^ 2 + 108 * X ^ 3 - 117 * X ^ 4 + 36 * X ^ 5 : ℚ⟦X⟧) + (-18 + 54 * X - 54 * X ^ 2 - 108 * X ^ 3 + 189 * X ^ 4 - 63 * X ^ 5 - 81 * X ^ 6 : ℚ⟦X⟧) * G + (-18 * X ^ 3 + 36 * X ^ 4 - 18 * X ^ 5 - 108 * X ^ 6 + 54 * X ^ 7 : ℚ⟦X⟧) * G ^ 2) * ((-2 + X : ℚ⟦X⟧) + (2 - 2 * X : ℚ⟦X⟧) * G + (3 * X ^ 3 : ℚ⟦X⟧) * G ^ 2) = (-9 * X ^ 2 + 54 * X ^ 3 - 63 * X ^ 4 - 54 * X ^ 5 + 279 * X ^ 6 : ℚ⟦X⟧) := by
    linear_combination (-((36 - 108 * X + 108 * X ^ 2 + 234 * X ^ 3 - 405 * X ^ 4 + 135 * X ^ 5 + 243 * X ^ 6 : ℚ⟦X⟧) + (54 * X ^ 3 - 108 * X ^ 4 + 54 * X ^ 5 + 324 * X ^ 6 - 162 * X ^ 7 : ℚ⟦X⟧) * G)) * hP
  have hd0 : (-9 + 54 * X - 63 * X ^ 2 - 54 * X ^ 3 + 279 * X ^ 4 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    have kc : constantCoeff (9 : ℚ⟦X⟧) = 9 := map_ofNat constantCoeff 9
    simp [kc] at h'
  have hdisc : (-9 * X ^ 2 + 54 * X ^ 3 - 63 * X ^ 4 - 54 * X ^ 5 + 279 * X ^ 6 : ℚ⟦X⟧) ≠ 0 := by
    have e : (-9 * X ^ 2 + 54 * X ^ 3 - 63 * X ^ 4 - 54 * X ^ 5 + 279 * X ^ 6 : ℚ⟦X⟧) = X ^ 2 * (-9 + 54 * X - 63 * X ^ 2 - 54 * X ^ 3 + 279 * X ^ 4 : ℚ⟦X⟧) := by ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 X_ne_zero) hd0
  have hPy : Py ≠ 0 := fun h => by
    dsimp [Py] at h
    rw [h, mul_zero] at hres
    exact hdisc hres.symm
  have h2 := (mul_eq_zero.1 hfull).resolve_left (pow_ne_zero 3 hPy)
  simp only [map_one, map_ofNat, map_neg]; linear_combination h2

end A006343Aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a006343.main := by
  open PowerSeries in
  intro G hG _ _ n hn
  have hP : (1 : ℚ⟦X⟧) + (-2 + X : ℚ⟦X⟧) * G + (1 - X : ℚ⟦X⟧) * G ^ 2 + (X ^ 3 : ℚ⟦X⟧) * G ^ 3 = 0 := by
    linear_combination hG
  have h := congrArg (coeff n) (A006343Aux.key G hP)
  simp only [map_add, coeff_C_mul, coeff_X_pow, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero] at h
  rw [A006343Aux.cX2 2 n (by omega), A006343Aux.cX2 3 n (by omega), A006343Aux.cX2 4 n (by omega), A006343Aux.cX2 5 n (by omega), A006343Aux.cX2 6 n (by omega), A006343Aux.cX2 7 n (by omega), A006343Aux.cX1 1 n (by omega), A006343Aux.cX1 2 n (by omega), A006343Aux.cX1 3 n (by omega), A006343Aux.cX1 4 n (by omega), A006343Aux.cX1 5 n (by omega), A006343Aux.cX1 6 n (by omega), A006343Aux.cX0 0 n (by omega), A006343Aux.cX0 1 n (by omega), A006343Aux.cX0 2 n (by omega), A006343Aux.cX0 3 n (by omega), A006343Aux.cX0 4 n (by omega), A006343Aux.cX0 5 n (by omega)] at h
  simp only [show n + 2 - 2 = n by omega, show n + 2 - 3 = n - 1 by omega, show n + 2 - 4 = n - 2 by omega, show n + 2 - 5 = n - 3 by omega, show n + 2 - 6 = n - 4 by omega, show n + 2 - 7 = n - 5 by omega, show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega, show n + 1 - 4 = n - 3 by omega, show n + 1 - 5 = n - 4 by omega, show n + 1 - 6 = n - 5 by omega, Nat.sub_zero] at h
  linear_combination h
