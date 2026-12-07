import OMAStatements.S_oeis_a055392

namespace A055392Aux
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
    (hP : (X) + (1)*G + (-2)*G^3 + (1)*G^4 = 0)
    (h0 : constantCoeff G = (1 : ℚ)) :
    C (500 : ℚ) * (X ^ 2 * derivative ℚ (derivative ℚ G)) +
      C (500) * (X ^ 3 * derivative ℚ (derivative ℚ G)) +
      C (500) * (X ^ 4 * derivative ℚ (derivative ℚ G)) +
      C (-140161) * (X ^ 5 * derivative ℚ (derivative ℚ G)) +
      C (500) * (X ^ 6 * derivative ℚ (derivative ℚ G)) +
      C (1568576) * (X ^ 7 * derivative ℚ (derivative ℚ G)) +
      C (-200 : ℚ) * (X ^ 2 * derivative ℚ G) +
      C (-6760) * (X ^ 3 * derivative ℚ G) +
      C (-14568) * (X ^ 4 * derivative ℚ G) +
      C (-48518) * (X ^ 5 * derivative ℚ G) +
      C (1568576) * (X ^ 6 * derivative ℚ G) +
      C (400 : ℚ) * (X ^ 2 * G) +
      C (720) * (X ^ 3 * G) +
      C (6096) * (X ^ 4 * G) +
      C (-98036) * (X ^ 5 * G) = C (200 : ℚ) * X ^ 2 + C (360) * X ^ 3 + C (3048) * X ^ 4 + C (-49018) * X ^ 5 := by
  set D1 := derivative ℚ G; set D2 := derivative ℚ D1
  let Px : ℚ⟦X⟧ := (1)
  let Py : ℚ⟦X⟧ := (1) + (-6)*G^2 + (4)*G^3
  let Pxx : ℚ⟦X⟧ := 0
  let Pxy : ℚ⟦X⟧ := 0
  let Pyy : ℚ⟦X⟧ := (-12)*G + (12)*G^2
  have hd1 : Px + Py * D1 = 0 := by
    have h := congrArg (derivative ℚ) hP
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 2] at h
    dsimp [Px, Py]; change _ = (0 : ℚ⟦X⟧) at h; linear_combination h
  have hd2 : Pxx + 2 * Pxy * D1 + Pyy * D1 ^ 2 + Py * D2 = 0 := by
    have h := congrArg (derivative ℚ) hd1
    dsimp [Px, Py] at h
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 4, dnum 6] at h
    dsimp [Pxx, Pxy, Pyy, Py]; change _ = (0 : ℚ⟦X⟧) at h; linear_combination h
  let P2 := -(Pxx * Py ^ 2 - 2 * Pxy * Px * Py + Pyy * Px ^ 2)
  have hD1 : Py * D1 = -Px := by linear_combination hd1
  have hD2 : Py ^ 3 * D2 = P2 := by dsimp [P2]; linear_combination Py ^ 2 * hd2 - (2 * Pxy * Py + Pyy * (Py * D1 - Px)) * hd1
  have hfull : Py ^ 3 * (((500*X^2 + 500*X^3 + 500*X^4 - 140161*X^5 + 500*X^6 + 1568576*X^7)) * D2 + ((-200*X^2 - 6760*X^3 - 14568*X^4 - 48518*X^5 + 1568576*X^6)) * D1 + ((400*X^2 + 720*X^3 + 6096*X^4 - 98036*X^5)) * G - ((200*X^2 + 360*X^3 + 3048*X^4 - 49018*X^5))) = 0 := by
    have h : Py ^ 3 * (((500*X^2 + 500*X^3 + 500*X^4 - 140161*X^5 + 500*X^6 + 1568576*X^7)) * D2 + ((-200*X^2 - 6760*X^3 - 14568*X^4 - 48518*X^5 + 1568576*X^6)) * D1 + ((400*X^2 + 720*X^3 + 6096*X^4 - 98036*X^5)) * G - ((200*X^2 + 360*X^3 + 3048*X^4 - 49018*X^5))) =
        ((500*X^2 + 500*X^3 + 500*X^4 - 140161*X^5 + 500*X^6 + 1568576*X^7)) * (Py ^ 3 * D2) + ((-200*X^2 - 6760*X^3 - 14568*X^4 - 48518*X^5 + 1568576*X^6)) * Py ^ 2 * (Py * D1) + (((400*X^2 + 720*X^3 + 6096*X^4 - 98036*X^5)) * G - ((200*X^2 + 360*X^3 + 3048*X^4 - 49018*X^5))) * Py ^ 3 := by ring
    rw [h, hD2, hD1]
    dsimp [P2, Px, Py, Pxx, Pxy, Pyy]
    linear_combination ((6400*X^2 + 11520*X^3 + 97536*X^4 - 1568576*X^5) + (-4800*X^2 - 85440*X^3 - 211392*X^4 + 6000*X^5 + 18822912*X^6)*G + (4800*X^2 + 85440*X^3 + 211392*X^4 - 6000*X^5 - 18822912*X^6)*G^2 + (-25600*X^2 - 46080*X^3 - 390144*X^4 + 6274304*X^5)*G^3 + (76800*X^2 + 138240*X^3 + 1170432*X^4 - 18822912*X^5)*G^4 + (-76800*X^2 - 138240*X^3 - 1170432*X^4 + 18822912*X^5)*G^5 + (25600*X^2 + 46080*X^3 + 390144*X^4 - 6274304*X^5)*G^6) * hP
  have hPy : Py ≠ 0 := fun h => by
    have h' := congrArg constantCoeff h; simp [Py, h0, map_ofNat] at h'; try norm_num at h'
  have h2 := (mul_eq_zero.1 hfull).resolve_left (pow_ne_zero 3 hPy)
  simp only [map_one, map_ofNat, map_neg]; linear_combination h2

end A055392Aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a055392.main := by
  open PowerSeries in
  intro T W G hT _ hW _ hG h0 n hn
  have hn : ((2)) * ((8)) = (16 : ℚ⟦X⟧) := by
    linear_combination (0 : ℚ⟦X⟧) * hT
  have hnu0 : (16 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    have kc : constantCoeff (16 : ℚ⟦X⟧) = 16 := map_ofNat constantCoeff 16
    simp [kc] at h'
  have hnu : (16 : ℚ⟦X⟧) ≠ 0 := by
    have e : (16 : ℚ⟦X⟧) = X ^ 0 * (16 : ℚ⟦X⟧) := by ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 0 X_ne_zero) hnu0
  have hN1 : ((2) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hn
    exact hnu hn.symm
  have hM : ((2)) ^ 4 * ((X : ℚ⟦X⟧) + (1 : ℚ⟦X⟧) * G + (-2 : ℚ⟦X⟧) * G ^ 3 + (1 : ℚ⟦X⟧) * G ^ 4) = 0 := by
    linear_combination ((4)) * hT +
      ((-3) + (1) * W ^ 2 + (-2) * T) * hW +
      ((5) + (-5) * W + (-1) * W ^ 2 + (1) * W ^ 3 + (-6) * G + (-4) * G * W + (2) * G * W ^ 2 + (-12) * G ^ 2 + (4) * G ^ 2 * W + (8) * G ^ 3) * hG
  have hP : (X : ℚ⟦X⟧) + (1 : ℚ⟦X⟧) * G + (-2 : ℚ⟦X⟧) * G ^ 3 + (1 : ℚ⟦X⟧) * G ^ 4 = 0 := (mul_eq_zero.mp hM).resolve_left (pow_ne_zero 4 hN1)
  have h0c : constantCoeff G = (1 : ℚ) := by
    simpa using h0
  have h := congrArg (coeff n) (A055392Aux.key G hP h0c)
  simp only [map_add, coeff_C_mul, coeff_X_pow, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, ↓reduceIte, mul_zero, add_zero] at h
  rw [A055392Aux.cX2 2 n (by omega), A055392Aux.cX2 3 n (by omega), A055392Aux.cX2 4 n (by omega), A055392Aux.cX2 5 n (by omega), A055392Aux.cX2 6 n (by omega), A055392Aux.cX2 7 n (by omega), A055392Aux.cX1 2 n (by omega), A055392Aux.cX1 3 n (by omega), A055392Aux.cX1 4 n (by omega), A055392Aux.cX1 5 n (by omega), A055392Aux.cX1 6 n (by omega), A055392Aux.cX0 2 n (by omega), A055392Aux.cX0 3 n (by omega), A055392Aux.cX0 4 n (by omega), A055392Aux.cX0 5 n (by omega)] at h
  simp only [show n + 2 - 2 = n by omega, show n + 2 - 3 = n - 1 by omega, show n + 2 - 4 = n - 2 by omega, show n + 2 - 5 = n - 3 by omega, show n + 2 - 6 = n - 4 by omega, show n + 2 - 7 = n - 5 by omega, show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega, show n + 1 - 4 = n - 3 by omega, show n + 1 - 5 = n - 4 by omega, show n + 1 - 6 = n - 5 by omega, Nat.sub_zero] at h
  linear_combination h
