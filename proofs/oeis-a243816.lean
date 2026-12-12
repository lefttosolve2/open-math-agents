import OMAStatements.S_oeis_a243816

namespace A243816

open PowerSeries

noncomputable section

abbrev d := derivative ℚ
abbrev θ (f : ℚ⟦X⟧) : ℚ⟦X⟧ := d f * X

lemma d_ofNat (n : ℕ) [n.AtLeastTwo] : d (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ n

lemma c0_ofNat (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = OfNat.ofNat n := map_ofNat constantCoeff n

lemma ne0 {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : f ≠ 0 :=
  fun hf => h (by rw [hf, map_zero])

lemma cancel {a b : ℚ⟦X⟧} (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

lemma coeff_θ (n : ℕ) (f : ℚ⟦X⟧) : coeff n (θ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [θ]
  | succ n => simp [θ, coeff_succ_mul_X, coeff_derivative]; ring

lemma coeff_X_pow_mul (f : ℚ⟦X⟧) : ∀ k m, coeff (m + k) (X ^ k * f) = coeff m f
  | 0, m => by simp
  | k + 1, m => by
    rw [pow_succ, mul_comm (X ^ k) X, mul_assoc, mul_comm X, ← Nat.add_assoc, coeff_succ_mul_X]
    exact coeff_X_pow_mul f k m

lemma coeff_mul_X_pow (f : ℚ⟦X⟧) {k n : ℕ} (h : k ≤ n) :
    coeff n (X ^ k * f) = coeff (n - k) f := by
  simpa [Nat.sub_add_cancel h] using coeff_X_pow_mul f k (n - k)

lemma coeff_X_mul (f : ℚ⟦X⟧) {n : ℕ} (h : 1 ≤ n) : coeff n (X * f) = coeff (n - 1) f := by
  simpa using coeff_mul_X_pow f h

lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n ((no_index (OfNat.ofNat k) : ℚ⟦X⟧) * f) = OfNat.ofNat k * coeff n f := by
  rw [← map_ofNat C k, coeff_C_mul]

def Nop (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  X * (8 * X - 1) * (15 * X - 4) * (4 * X ^ 2 + 1) ^ 2 * d (d (d f)) +
  2 * (4 * X ^ 2 + 1) * (720 * X ^ 4 - 216 * X ^ 3 + 80 * X ^ 2 - 7 * X + 1) * d (d f) +
  2 * (200 * X ^ 3 - 106 * X ^ 2 - 2 * X - 3) * d f -
  8 * (50 * X ^ 2 - 10 * X + 1) * f

def Lθ (G : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  θ (θ (θ ((4 - 47 * X + 152 * X ^ 2 - 376 * X ^ 3 + 1024 * X ^ 4 - 752 * X ^ 5 + 1920 * X ^ 6) * G))) +
  θ (θ ((-10 + 268 * X - 1200 * X ^ 2 + 4024 * X ^ 3 - 13280 * X ^ 4 + 11808 * X ^ 5 - 34560 * X ^ 6) * G)) +
  θ ((6 - 481 * X + 3108 * X ^ 2 - 14468 * X ^ 3 + 57456 * X ^ 4 - 61456 * X ^ 5 + 205440 * X ^ 6) * G) +
  (260 * X - 2640 * X ^ 2 + 17420 * X ^ 3 - 83280 * X ^ 4 + 106080 * X ^ 5 - 403200 * X ^ 6) * G

lemma Lθ_eq_Nop (G : ℚ⟦X⟧) : 4 * Lθ G = X ^ 2 * Nop (4 * G) := by
  simp [Lθ, Nop, θ, d_ofNat]; ring

end

end A243816

open PowerSeries A243816 in
theorem OMA.solution : type_of% @OMA.S_oeis_a243816.main := by
  intro T U G hT hT0 hU hU0 hG _ n hn
  set V : ℚ⟦X⟧ := (1 + T) * U
  have hq : (4 * X ^ 2 + 1 : ℚ⟦X⟧) ≠ 0 := ne0 (by simp [c0_ofNat])
  have h15 : (15 * X - 4 : ℚ⟦X⟧) ≠ 0 := ne0 (by simp [c0_ofNat])
  have h7 : (7 * X - 3 : ℚ⟦X⟧) ≠ 0 := ne0 (by simp [c0_ofNat])
  have hVne : (2 * V : ℚ⟦X⟧) ≠ 0 := ne0 (by
    have hT0' : constantCoeff T = 1 := by simpa using hT0
    have hU0' : constantCoeff U = 1 := by simpa using hU0
    simp [V, hT0', hU0', c0_ofNat])
  have hD : X * U + T - X - 1 ≠ 0 := right_ne_zero_of_mul (a := G) fun h =>
    mul_ne_zero (ne0 (by simp [c0_ofNat])) (pow_ne_zero 3 X_ne_zero)
      (show (4 * X ^ 3 : ℚ⟦X⟧) = 0 by linear_combination (T + 1) * (hG.symm.trans h) - X * hT)
  have h4G : 4 * G = -1 + 4 * X - T - V := by
    rw [← sub_eq_zero]; apply cancel hD
    linear_combination 4 * hG + (T + 1) * hU + (U - 1) * hT
  have hV2 : V ^ 2 = (2 - 8 * X + 4 * X ^ 2) + (2 - 8 * X) * T := by
    rw [← sub_eq_zero]; apply cancel X_ne_zero
    linear_combination (1 + T) ^ 2 * hU + (X - 2 - 2 * T) * hT
  have hT1 : (4 * X ^ 2 + 1) * d T - 4 * X * T = 0 := by
    have hd := congrArg d hT; simp [d_ofNat] at hd
    apply cancel (ne0 (by simp [c0_ofNat])) (a := 2)
    linear_combination T * hd - 2 * d T * hT
  have hT2 : (4 * X ^ 2 + 1) * d (d T) + 4 * X * d T - 4 * T = 0 := by
    have hd := congrArg d hT1; simp [d_ofNat] at hd; linear_combination hd
  have hT3 : (4 * X ^ 2 + 1) * d (d (d T)) + 12 * X * d (d T) = 0 := by
    have hd := congrArg d hT2; simp [d_ofNat] at hd; linear_combination hd
  have hNT : Nop T = 0 := by
    unfold Nop
    linear_combination
      X * (8 * X - 1) * (15 * X - 4) * (4 * X ^ 2 + 1) * hT3 +
      2 * (66 * X ^ 3 + 56 * X ^ 2 - 7 * X + 1) * hT2 -
      6 * (22 * X ^ 2 + 2 * X + 1) * hT1
  set A : ℚ⟦X⟧ := X * (15 * X - 4) * (4 * X ^ 2 + 1)
  set B : ℚ⟦X⟧ := 3 * (4 * X ^ 2 + 1) * (5 * X - 1)
  set C : ℚ⟦X⟧ := 7 * X - 3
  have hV1 : A * d V - B * V + C * T * V = 0 := by
    have hd := congrArg d hV2; simp [d_ofNat] at hd
    apply cancel hVne
    linear_combination A * hd + (-2 * B + 2 * C * T) * hV2 +
      X * (15 * X - 4) * (2 - 8 * X) * hT1 - 4 * (4 * X - 1) * C * hT
  have hCTV1 : C * T * d V - (4 * (15 * X ^ 2 - 2 * X + 3) * V - B * d V) = 0 := by
    apply cancel (mul_ne_zero (mul_ne_zero X_ne_zero h15) hq)
    linear_combination (C * T + B) * hV1 - C ^ 2 * V * hT
  have hBV : X * C * (15 * X - 4) * (4 * X ^ 2 + 1) * d (d V) -
      (124 * X ^ 3 + 81 * X ^ 2 - 42 * X + 6) * d V + 4 * (31 * X ^ 2 + 18 * X - 3) * V = 0 := by
    have hd := congrArg d hV1; simp [A, B, C, d_ofNat] at hd
    apply cancel hq
    linear_combination C * (4 * X ^ 2 + 1) * hd - (7 * (4 * X ^ 2 + 1) + 4 * X * C) * hV1 -
      C ^ 2 * V * hT1 - (4 * X ^ 2 + 1) * C * hCTV1
  have hNV : Nop V = 0 := by
    have hd := congrArg d hBV; simp [C, d_ofNat] at hd
    apply cancel h7; unfold Nop
    linear_combination (8 * X - 1) * (4 * X ^ 2 + 1) * hd - 4 * (16 * X ^ 2 - X + 2) * hBV
  have hN1 : Nop (-1 + 4 * X) = -16 * (8 * X ^ 2 + 8 * X + 1) := by
    simp [Nop, d_ofNat]; ring
  have hN4G : Nop (4 * G) = -16 * (8 * X ^ 2 + 8 * X + 1) := by
    rw [h4G]; simp only [Nop, map_add, map_sub] at hN1 hNT hNV ⊢
    linear_combination hN1 - hNT - hNV
  have hL : 4 * Lθ G = -(16 * X ^ 2 + 128 * X ^ 3 + 128 * X ^ 4) := by
    rw [Lθ_eq_Nop, hN4G]; ring
  have hc := congrArg (coeff n) hL
  have h0n : coeff n (-(16 * X ^ 2 + 128 * X ^ 3 + 128 * X ^ 4) : ℚ⟦X⟧) = 0 := by
    simp [coeff_ofNat_mul, coeff_X_pow,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]
  rw [h0n] at hc
  simp only [Lθ, coeff_θ, map_add, map_sub, map_neg, add_mul, sub_mul, neg_mul,
    mul_assoc, coeff_ofNat_mul, coeff_X_mul G (by omega : 1 ≤ n),
    coeff_mul_X_pow G (by omega : 2 ≤ n), coeff_mul_X_pow G (by omega : 3 ≤ n),
    coeff_mul_X_pow G (by omega : 4 ≤ n), coeff_mul_X_pow G (by omega : 5 ≤ n),
    coeff_mul_X_pow G hn] at hc
  linear_combination hc / 4
