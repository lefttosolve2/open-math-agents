import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @Cylonyx

/-!
Taking determinants recovers the signed power equation, so the existing
common-residue argument applies to the matrix data. Split the unit
exponent into zero and the remaining positive exponents below 23.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1_H2_R1

private theorem signed_power_of_matrix_factorization {Y Z u v w : ℤ} {t r : ℕ}
    (hnorm : u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y)
    (hmat :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ r *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23) :
    (2 : ℤ) ^ (69 * t + 1) + Y ^ 23 = Z ^ 3 := by
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_pow, Matrix.det_pow] at hdet
  have hunit : Matrix.det (!![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1]) = 1 := by
    simp [Matrix.det_fin_three]
  have hnorm_det : Matrix.det (!![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u]) = Y := by
    rw [← hnorm]
    simp [Matrix.det_fin_three]
    ring
  rw [hunit, hnorm_det, one_pow, one_mul] at hdet
  simp [Matrix.det_fin_three] at hdet
  rw [show 69 * t + 1 = 23 * t * 3 + 1 by omega, pow_succ', pow_mul]
  linear_combination -hdet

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

/-- The existing common residue parameter applies to the accepted matrix data. -/
private theorem common_residue_of_matrix_factorization {Y Z u v w : ℤ} {t r : ℕ}
    (hY : Odd Y) (hZ : Odd Z)
    (hnorm : u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y)
    (hmat :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ r *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23) :
    ∃ a : ZMod (2 ^ (69 * t + 2)),
      a ^ 3 = (Y : ZMod (2 ^ (69 * t + 2))) + (2 : ZMod (2 ^ (69 * t + 2))) ^ (69 * t + 1) ∧
      a ^ 23 = (Z : ZMod (2 ^ (69 * t + 2))) := by
  exact first_lift (by omega) hY hZ (signed_power_of_matrix_factorization hnorm hmat)

/-- The unit exponent is zero and the right side is a single 23rd power. -/
def H1 : Prop :=
  ∀ Y Z : ℤ, ∀ t : ℕ, ∀ u v w : ℤ,
    0 < t → Even t → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    Z % 3 = 1 → Y % 9 = 8 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y →
    (∃ a : ZMod (2 ^ (69 * t + 2)),
      a ^ 3 = (Y : ZMod (2 ^ (69 * t + 2))) + (2 : ZMod (2 ^ (69 * t + 2))) ^ (69 * t + 1) ∧
      a ^ 23 = (Z : ZMod (2 ^ (69 * t + 2)))) →
    !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
       -((2 : ℤ) ^ (23 * t)), Z, 0;
       0, -((2 : ℤ) ^ (23 * t)), Z] ≠
      !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23

/-- The unit exponent is between 1 and 22. -/
def H2 : Prop :=
  ∀ Y Z : ℤ, ∀ t r : ℕ, ∀ u v w : ℤ,
    0 < t → Even t → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    Z % 3 = 1 → Y % 9 = 8 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    0 < r → r < 23 → u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y →
    (∃ a : ZMod (2 ^ (69 * t + 2)),
      a ^ 3 = (Y : ZMod (2 ^ (69 * t + 2))) + (2 : ZMod (2 ^ (69 * t + 2))) ^ (69 * t + 1) ∧
      a ^ 23 = (Z : ZMod (2 ^ (69 * t + 2)))) →
    !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
       -((2 : ℤ) ^ (23 * t)), Z, 0;
       0, -((2 : ℤ) ^ (23 * t)), Z] ≠
      !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ r *
      !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 Y Z t r u v w ht htEven hY hZ hcop h3Y hY5 hZ3 hZmod hYmod
    hcube47 hZ47 h70 h16 h8 hr hnorm hmat
  have hres := common_residue_of_matrix_factorization hY hZ hnorm hmat
  by_cases hzero : r = 0
  · exact h1 Y Z t u v w ht htEven hY hZ hcop h3Y hY5 hZ3 hZmod hYmod
      hcube47 hZ47 h70 h16 h8 hnorm hres (by simpa only [hzero, pow_zero, one_mul] using hmat)
  · exact h2 Y Z t r u v w ht htEven hY hZ hcop h3Y hY5 hZ3 hZmod hYmod
      hcube47 hZ47 h70 h16 h8 (Nat.pos_of_ne_zero hzero) hr hnorm hres hmat

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1_H2_R1
