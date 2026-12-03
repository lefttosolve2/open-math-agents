import OMAStatements.S_arxiv_2411_02312
import Mathlib

/-!
Write every quantum integer in terms of `A = y^a`, `B = y^b` (so `y^(a+b) = A B` and
`(y^2)^n = (y^n)^2`), with the denominators `d = y - y⁻¹` and `D = y^2 - y⁻²` kept as opaque
nonzero quantities (`[2] = D / d`). Both identities then become rational identities in
`A, B, d, D`, which `field_simp` and `ring` close.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_02312.main := by
  intro K _ y hy hy4 a b
  have h2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hd : y - y⁻¹ ≠ 0 := by
    intro h
    apply hy4
    have e : (y - y⁻¹) * y * (y ^ 2 + 1) = y ^ 4 - 1 := by
      rw [sub_mul y, inv_mul_cancel₀ hy]
      ring
    rw [h, zero_mul, zero_mul] at e
    linear_combination -e
  have hD : y ^ 2 - (y ^ 2)⁻¹ ≠ 0 := by
    intro h
    apply hy4
    have e : (y ^ 2 - (y ^ 2)⁻¹) * y ^ 2 = y ^ 4 - 1 := by
      rw [sub_mul, inv_mul_cancel₀ h2]
      ring
    rw [h, zero_mul] at e
    linear_combination -e
  have hpow : ∀ n : ℤ, (y ^ 2) ^ n = (y ^ n) ^ 2 := fun n => by
    rw [sq, sq, mul_zpow]
  have hq : ∀ n : ℤ, OMA.S_arxiv_2411_02312.qint y n = (y ^ n - (y ^ n)⁻¹) / (y - y⁻¹) :=
    fun n => by rw [OMA.S_arxiv_2411_02312.qint, zpow_neg]
  have hq2 : ∀ n : ℤ, OMA.S_arxiv_2411_02312.qint2 y n =
      ((y ^ n) ^ 2 - ((y ^ n) ^ 2)⁻¹) / (y ^ 2 - (y ^ 2)⁻¹) :=
    fun n => by
      rw [OMA.S_arxiv_2411_02312.qint2, OMA.S_arxiv_2411_02312.qint, zpow_neg, hpow]
  have hA : y ^ a ≠ 0 := zpow_ne_zero a hy
  have hB : y ^ b ≠ 0 := zpow_ne_zero b hy
  rw [hq2 a, hq2 b, hq2 (a + b), hq a, hq b, hq (a + b), hq 2, zpow_add₀ hy, zpow_ofNat]
  generalize y - y⁻¹ = d at hd ⊢
  generalize y ^ 2 - (y ^ 2)⁻¹ = D at hD ⊢
  generalize y ^ a = A at hA ⊢
  generalize y ^ b = B at hB ⊢
  constructor
  · field_simp
    ring
  · field_simp
    ring
