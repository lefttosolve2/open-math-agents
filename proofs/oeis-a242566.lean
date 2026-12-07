import OMAStatements.S_oeis_a242566

namespace A242566Aux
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
    (hP : (X) + (-1)*G + (1 + X)*G^2 + (-2*X)*G^3 + (X)*G^4 = 0)
    (h0 : constantCoeff G = (0 : ℚ)) :
    C (4 : ℚ) * (X ^ 2 * derivative ℚ (derivative ℚ G)) +
      C (-49) * (X ^ 3 * derivative ℚ (derivative ℚ G)) +
      C (120) * (X ^ 4 * derivative ℚ (derivative ℚ G)) +
      C (196) * (X ^ 5 * derivative ℚ (derivative ℚ G)) +
      C (-544) * (X ^ 6 * derivative ℚ (derivative ℚ G)) +
      C (6 : ℚ) * (X ^ 1 * derivative ℚ G) +
      C (-50) * (X ^ 2 * derivative ℚ G) +
      C (96) * (X ^ 3 * derivative ℚ G) +
      C (396) * (X ^ 4 * derivative ℚ G) +
      C (-1088) * (X ^ 5 * derivative ℚ G) +
      C (12 : ℚ) * (X ^ 1 * G) +
      C (-36) * (X ^ 2 * G) = C (6 : ℚ) * X ^ 1 + C (-18) * X ^ 2 := by
  set D1 := derivative ℚ G; set D2 := derivative ℚ D1
  let Px : ℚ⟦X⟧ := (1) + (1)*G^2 + (-2)*G^3 + (1)*G^4
  let Py : ℚ⟦X⟧ := (-1) + (2 + 2*X)*G + (-6*X)*G^2 + (4*X)*G^3
  let Pxx : ℚ⟦X⟧ := 0
  let Pxy : ℚ⟦X⟧ := (2)*G + (-6)*G^2 + (4)*G^3
  let Pyy : ℚ⟦X⟧ := (2 + 2*X) + (-12*X)*G + (12*X)*G^2
  have hd1 : Px + Py * D1 = 0 := by
    have h := congrArg (derivative ℚ) hP
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 2] at h
    dsimp [Px, Py]; change _ = (0 : ℚ⟦X⟧) at h; linear_combination h
  have hd2 : Pxx + 2 * Pxy * D1 + Pyy * D1 ^ 2 + Py * D2 = 0 := by
    have h := congrArg (derivative ℚ) hd1
    dsimp [Px, Py] at h
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 2, dnum 4, dnum 6] at h
    dsimp [Pxx, Pxy, Pyy, Py]; change _ = (0 : ℚ⟦X⟧) at h; linear_combination h
  let P2 := -(Pxx * Py ^ 2 - 2 * Pxy * Px * Py + Pyy * Px ^ 2)
  have hD1 : Py * D1 = -Px := by linear_combination hd1
  have hD2 : Py ^ 3 * D2 = P2 := by dsimp [P2]; linear_combination Py ^ 2 * hd2 - (2 * Pxy * Py + Pyy * (Py * D1 - Px)) * hd1
  have hfull : Py ^ 3 * (((4*X^2 - 49*X^3 + 120*X^4 + 196*X^5 - 544*X^6)) * D2 + ((6*X - 50*X^2 + 96*X^3 + 396*X^4 - 1088*X^5)) * D1 + ((12*X - 36*X^2)) * G - ((6*X - 18*X^2))) = 0 := by
    have h : Py ^ 3 * (((4*X^2 - 49*X^3 + 120*X^4 + 196*X^5 - 544*X^6)) * D2 + ((6*X - 50*X^2 + 96*X^3 + 396*X^4 - 1088*X^5)) * D1 + ((12*X - 36*X^2)) * G - ((6*X - 18*X^2))) =
        ((4*X^2 - 49*X^3 + 120*X^4 + 196*X^5 - 544*X^6)) * (Py ^ 3 * D2) + ((6*X - 50*X^2 + 96*X^3 + 396*X^4 - 1088*X^5)) * Py ^ 2 * (Py * D1) + (((12*X - 36*X^2)) * G - ((6*X - 18*X^2))) * Py ^ 3 := by ring
    rw [h, hD2, hD1]
    dsimp [P2, Px, Py, Pxx, Pxy, Pyy]
    linear_combination ((24*X - 6*X^2 - 538*X^3 + 456*X^4 + 696*X^5 + 1088*X^6) + (-90*X - 2*X^2 + 1356*X^3 - 1416*X^4 + 1264*X^5 - 6528*X^6)*G + (66*X + 680*X^2 - 2938*X^3 - 576*X^4 + 1592*X^5 + 7616*X^6)*G^2 + (48*X - 1340*X^2 + 2576*X^3 + 5424*X^4 - 3296*X^5 - 8704*X^6)*G^3 + (-24*X + 630*X^2 + 182*X^3 - 6312*X^4 - 4392*X^5 + 20672*X^6)*G^4 + (48*X^2 - 1764*X^3 + 4320*X^4 + 7248*X^5 - 19584*X^6)*G^5 + (-16*X^2 + 588*X^3 - 1440*X^4 - 2416*X^5 + 6528*X^6)*G^6) * hP
  have hPy : Py ≠ 0 := fun h => by
    have h' := congrArg constantCoeff h; simp [Py, h0, map_ofNat] at h'; try norm_num at h'
  have h2 := (mul_eq_zero.1 hfull).resolve_left (pow_ne_zero 3 hPy)
  simp only [map_one, map_ofNat, map_neg]; linear_combination h2

end A242566Aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a242566.main := by
  open PowerSeries in
  intro T U G hT _ hU _ hG h0 n hn
  have hM : ((16 : ℚ⟦X⟧) * X ^ 1) * ((X : ℚ⟦X⟧) + (-1 : ℚ⟦X⟧) * G + (1 + X : ℚ⟦X⟧) * G ^ 2 + (-2 * X : ℚ⟦X⟧) * G ^ 3 + (X : ℚ⟦X⟧) * G ^ 4) = 0 := by
    linear_combination ((4)) * hT + ((2) + (2) * T + (-1) * X + (1) * X * U ^ 2) * hU + ((-4) * X + (-4) * X * U + (8) * X * G + (1) * X ^ 2 + (1) * X ^ 2 * U + (-1) * X ^ 2 * U ^ 2 + (-1) * X ^ 2 * U ^ 3 + (2) * X ^ 2 * G + (4) * X ^ 2 * G * U + (2) * X ^ 2 * G * U ^ 2 + (-12) * X ^ 2 * G ^ 2 + (-4) * X ^ 2 * G ^ 2 * U + (8) * X ^ 2 * G ^ 3) * hG
  have hc : (16 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    rw [map_ofNat constantCoeff, map_zero] at h'
    norm_num at h'
  have hMne : ((16 : ℚ⟦X⟧) * X ^ 1) ≠ 0 := mul_ne_zero hc (pow_ne_zero 1 X_ne_zero)
  have hP : (X : ℚ⟦X⟧) + (-1 : ℚ⟦X⟧) * G + (1 + X : ℚ⟦X⟧) * G ^ 2 + (-2 * X : ℚ⟦X⟧) * G ^ 3 + (X : ℚ⟦X⟧) * G ^ 4 = 0 := (mul_eq_zero.mp hM).resolve_left hMne
  have h0c : constantCoeff G = (0 : ℚ) := by
    simpa using h0
  have h := congrArg (coeff n) (A242566Aux.key G hP h0c)
  simp only [map_add, coeff_C_mul, coeff_X_pow, show n ≠ 1 by omega, show n ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero] at h
  rw [A242566Aux.cX2 2 n (by omega), A242566Aux.cX2 3 n (by omega), A242566Aux.cX2 4 n (by omega), A242566Aux.cX2 5 n (by omega), A242566Aux.cX2 6 n (by omega), A242566Aux.cX1 1 n (by omega), A242566Aux.cX1 2 n (by omega), A242566Aux.cX1 3 n (by omega), A242566Aux.cX1 4 n (by omega), A242566Aux.cX1 5 n (by omega), A242566Aux.cX0 1 n (by omega), A242566Aux.cX0 2 n (by omega)] at h
  simp only [show n + 2 - 2 = n by omega, show n + 2 - 3 = n - 1 by omega, show n + 2 - 4 = n - 2 by omega, show n + 2 - 5 = n - 3 by omega, show n + 2 - 6 = n - 4 by omega, show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega, show n + 1 - 4 = n - 3 by omega, show n + 1 - 5 = n - 4 by omega, Nat.sub_zero] at h
  linear_combination h
