import OMAStatements.S_oeis_a261196

namespace A261196Aux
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
    (hP : (-1) + (-16*X)*G^2 + (1)*G^4 = 0)
    (h0 : constantCoeff G = (1 : ℚ)) :
    C (1 : ℚ) * (X ^ 2 * derivative ℚ (derivative ℚ G)) +
      C (1) * (X ^ 3 * derivative ℚ (derivative ℚ G)) +
      C (64) * (X ^ 4 * derivative ℚ (derivative ℚ G)) +
      C (64) * (X ^ 5 * derivative ℚ (derivative ℚ G)) +
      C (64 : ℚ) * (X ^ 3 * derivative ℚ G) +
      C (64) * (X ^ 4 * derivative ℚ G) +
      C (-16 : ℚ) * (X ^ 2 * G) +
      C (-16) * (X ^ 3 * G) = (0 : ℚ⟦X⟧) := by
  set D1 := derivative ℚ G; set D2 := derivative ℚ D1
  let Px : ℚ⟦X⟧ := (-16)*G^2
  let Py : ℚ⟦X⟧ := (-32*X)*G + (4)*G^3
  let Pxx : ℚ⟦X⟧ := 0
  let Pxy : ℚ⟦X⟧ := (-32)*G
  let Pyy : ℚ⟦X⟧ := (-32*X) + (12)*G^2
  have hd1 : Px + Py * D1 = 0 := by
    have h := congrArg (derivative ℚ) hP
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 16] at h
    dsimp [Px, Py]; change _ = (0 : ℚ⟦X⟧) at h; linear_combination h
  have hd2 : Pxx + 2 * Pxy * D1 + Pyy * D1 ^ 2 + Py * D2 = 0 := by
    have h := congrArg (derivative ℚ) hd1
    dsimp [Px, Py] at h
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 4, dnum 16, dnum 32] at h
    dsimp [Pxx, Pxy, Pyy, Py]; change _ = (0 : ℚ⟦X⟧) at h; linear_combination h
  let P2 := -(Pxx * Py ^ 2 - 2 * Pxy * Px * Py + Pyy * Px ^ 2)
  have hD1 : Py * D1 = -Px := by linear_combination hd1
  have hD2 : Py ^ 3 * D2 = P2 := by dsimp [P2]; linear_combination Py ^ 2 * hd2 - (2 * Pxy * Py + Pyy * (Py * D1 - Px)) * hd1
  have hfull : Py ^ 3 * (((X^2 + X^3 + 64*X^4 + 64*X^5)) * D2 + ((64*X^3 + 64*X^4)) * D1 + ((-16*X^2 - 16*X^3)) * G - (0)) = 0 := by
    have h : Py ^ 3 * (((X^2 + X^3 + 64*X^4 + 64*X^5)) * D2 + ((64*X^3 + 64*X^4)) * D1 + ((-16*X^2 - 16*X^3)) * G - (0)) =
        ((X^2 + X^3 + 64*X^4 + 64*X^5)) * (Py ^ 3 * D2) + ((64*X^3 + 64*X^4)) * Py ^ 2 * (Py * D1) + (((-16*X^2 - 16*X^3)) * G - (0)) * Py ^ 3 := by ring
    rw [h, hD2, hD1]
    dsimp [P2, Px, Py, Pxx, Pxy, Pyy]
    linear_combination ((24576*X^3 + 24576*X^4)*G^4 + (-1024*X^2 - 1024*X^3)*G^6) * hP
  have hPy : Py ≠ 0 := fun h => by
    have h' := congrArg constantCoeff h; simp [Py, h0, map_ofNat] at h'; try norm_num at h'
  have h2 := (mul_eq_zero.1 hfull).resolve_left (pow_ne_zero 3 hPy)
  simp only [map_one, map_ofNat, map_neg]; linear_combination h2

end A261196Aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261196.main := by
  open PowerSeries in
  intro T G hT _ hG h0 n hn
  have hP : (-1 : ℚ⟦X⟧) + (-16 * X : ℚ⟦X⟧) * G ^ 2 + (1 : ℚ⟦X⟧) * G ^ 4 = 0 := by
    linear_combination (G ^ 2 - 8 * X + T) * hG + hT
  have h0c : constantCoeff G = (1 : ℚ) := by
    simpa using h0
  have h := congrArg (coeff n) (A261196Aux.key G hP h0c)
  simp only [map_add, map_zero, coeff_C_mul] at h
  rw [A261196Aux.cX2 2 n (by omega), A261196Aux.cX2 3 n (by omega), A261196Aux.cX2 4 n (by omega), A261196Aux.cX2 5 n (by omega), A261196Aux.cX1 3 n (by omega), A261196Aux.cX1 4 n (by omega), A261196Aux.cX0 2 n (by omega), A261196Aux.cX0 3 n (by omega)] at h
  simp only [show n + 2 - 2 = n by omega, show n + 2 - 3 = n - 1 by omega, show n + 2 - 4 = n - 2 by omega, show n + 2 - 5 = n - 3 by omega, show n + 1 - 3 = n - 2 by omega, show n + 1 - 4 = n - 3 by omega, Nat.sub_zero] at h
  linear_combination h
