import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1

-- Credit: @Cylonyx

/-!
# A common residue parameter at the first nonzero 2-adic digit

For odd Y and Z with Z³ − Y²³ = 2^N, the identity 3·8 − 23 = 1
gives the parameter Y⁸/Z modulo 2^(N+1). The cube coordinate is
shifted by 2^N and the 23rd-power coordinate is unchanged.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H2_R1

private theorem first_lift {Y Z : ℤ} {N : ℕ} (hN : 0 < N)
    (hY : Odd Y) (hZ : Odd Z) (heq : (2 : ℤ) ^ N + Y ^ 23 = Z ^ 3) :
    ∃ w : ZMod (2 ^ (N + 1)),
      w ^ 3 = (Y : ZMod (2 ^ (N + 1))) + (2 : ZMod (2 ^ (N + 1))) ^ N ∧
      w ^ 23 = (Z : ZMod (2 ^ (N + 1))) := by
  let M := 2 ^ (N + 1)
  let y : ZMod M := Y
  let z : ZMod M := Z
  let s : ZMod M := 2 ^ N
  have hcop : IsCoprime (2 : ℤ) Z := by
    obtain ⟨k, hk⟩ := hZ
    exact ⟨-k, 1, by omega⟩
  have hzunit : IsUnit z := by
    change IsUnit (Z : ZMod M)
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using hcop.pow_left (m := N + 1)
  have hzunit' := hzunit
  obtain ⟨zu, hzu⟩ := hzunit'
  let w : ZMod M := y ^ 8 * (↑zu⁻¹ : ZMod M)
  have hw : w * z = y ^ 8 := by
    rw [← hzu]
    exact Units.inv_mul_cancel_right _ _
  have hM : (2 : ZMod M) ^ (N + 1) = 0 := by
    simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self M)
  have h2s : 2 * s = 0 := by
    change 2 * (2 : ZMod M) ^ N = 0
    rwa [← pow_succ']
  have hs2 : s ^ 2 = 0 := by
    change ((2 : ZMod M) ^ N) ^ 2 = 0
    rw [← pow_mul, show N * 2 = N + 1 + (N - 1) by omega, pow_add, hM, zero_mul]
  have odd_mul (a : ℤ) (ha : Odd a) : (a : ZMod M) * s = s := by
    obtain ⟨k, hk⟩ := ha
    rw [hk, Int.cast_add, Int.cast_mul]
    push_cast
    linear_combination (k : ZMod M) * h2s
  have hys : y * s = s := odd_mul Y hY
  have hzs : z ^ 3 * s = s := by
    simpa only [Int.cast_pow, z] using odd_mul (Z ^ 3) hZ.pow
  have hrel : s + y ^ 23 = z ^ 3 := by
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_ofNat, s, y, z] using
      congrArg (fun a : ℤ => (a : ZMod M)) heq
  refine ⟨w, ?_, ?_⟩
  · apply (hzunit.pow 3).mul_right_cancel
    calc
      w ^ 3 * z ^ 3 = (y ^ 8) ^ 3 := by rw [← mul_pow, hw]
      _ = y * y ^ 23 := by rw [← pow_mul, ← pow_succ']
      _ = (y + s) * z ^ 3 := by
        linear_combination y * hrel - hys - hzs - h2s
  · have hsq : (y ^ 23) ^ 2 = (z ^ 3) ^ 2 := by
      rw [← hrel]
      linear_combination -hs2 - y ^ 23 * h2s
    apply (hzunit.pow 23).mul_right_cancel
    calc
      w ^ 23 * z ^ 23 = (y ^ 8) ^ 23 := by rw [← mul_pow, hw]
      _ = ((y ^ 23) ^ 2) ^ 4 := by simp only [← pow_mul]
      _ = ((z ^ 3) ^ 2) ^ 4 := by rw [hsq]
      _ = z * z ^ 23 := by rw [← pow_mul, ← pow_mul, ← pow_succ']

/-- Output divisible by 3, with the first lifted 2-adic parameter. -/
def H1 : Prop :=
  ∀ Y Z : ℤ, ∀ t : ℕ, 0 < t → Odd t → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs → Z % 3 = 0 → Y % 9 = 5 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    (let M := 2 ^ (69 * t + 2)
     ∃ w : ZMod M, w ^ 3 = (Y : ZMod M) + (2 : ZMod M) ^ (69 * t + 1) ∧
       w ^ 23 = (Z : ZMod M)) →
    2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 ≠ Z ^ 3

/-- Output congruent to 2 mod 3, with the first lifted 2-adic parameter. -/
def H2 : Prop :=
  ∀ Y Z : ℤ, ∀ t : ℕ, 0 < t → Odd t → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs → Z % 3 = 2 → Y % 9 = 1 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    (let M := 2 ^ (69 * t + 2)
     ∃ w : ZMod M, w ^ 3 = (Y : ZMod M) + (2 : ZMod M) ^ (69 * t + 1) ∧
       w ^ 23 = (Z : ZMod M)) →
    2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 ≠ Z ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 Y Z t ht hto hY hZ hc h3Y hY5 hZ3 h3 h47 hZ47 h70 h16 h8 heq
  have hbig : (2 : ℤ) ^ (69 * t + 1) + Y ^ 23 = Z ^ 3 := by
    rw [show 69 * t + 1 = 3 * t * 23 + 1 by omega, pow_succ', pow_mul]
    exact heq
  have hw := first_lift (by omega) hY hZ hbig
  rcases h3 with ⟨hZ0, hY5'⟩ | ⟨hZ2, hY1⟩
  · exact h1 Y Z t ht hto hY hZ hc h3Y hY5 hZ3 hZ0 hY5' h47 hZ47 h70 h16 h8 hw heq
  · exact h2 Y Z t ht hto hY hZ hc h3Y hY5 hZ3 hZ2 hY1 h47 hZ47 h70 h16 h8 hw heq

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H2_R1
