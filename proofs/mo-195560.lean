import OMAStatements.S_mo_195560
import Mathlib

/-!
Expand K^4 = (D - 5H)^4 as an integer combination of H^4 and terms D * a, push each D * a
through dx (D*a) = de (r a), reduce powers of z with the quadratic relation, and evaluate de
with de (p a) = 0 and de (p a * z) = ds a. Finally substitute n and m and use additivity of ds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_195560.main := by
  intro X E S _ _ _ r p dx de ds H D K z h k t n m hK hH hrH hrD hD hz hp hpz hn ht
  have e1 : dx (D * H ^ 3) = 0 := by
    rw [hD, map_pow, hrH, ← map_pow, hp]
  have e2 : dx (D * (H ^ 2 * D)) = -ds (h ^ 2) := by
    rw [hD, map_mul, map_pow, hrH, hrD, ← map_pow, mul_neg, map_neg, hpz]
  have e3 : dx (D * (H * D ^ 2)) = -ds (h * n) := by
    rw [hD, map_mul, map_pow, hrH, hrD]
    have q : p h * (-z) ^ 2 = p (-(h * m)) + p (-(h * n)) * z := by
      simp only [map_neg, map_mul]
      linear_combination (p h) * hz
    rw [q, map_add, hp, hpz, zero_add, map_neg]
  have e4 : dx (D * D ^ 3) = ds (m - n ^ 2) := by
    rw [hD, map_pow, hrD]
    have q : (-z) ^ 3 = p (-(n * m)) + p (m - n ^ 2) * z := by
      simp only [map_neg, map_mul, map_sub, map_pow]
      linear_combination (p n - z) * hz
    rw [q, map_add, hp, hpz, zero_add]
  have hK4 : K ^ 4 = (625 : ℤ) • H ^ 4 - (500 : ℤ) • (D * H ^ 3) + (150 : ℤ) • (D * (H ^ 2 * D))
      - (20 : ℤ) • (D * (H * D ^ 2)) + D * D ^ 3 := by
    subst hK
    simp only [zsmul_eq_mul]
    push_cast
    ring
  subst hn
  have f1 : h * (5 * h + k) = (5 : ℤ) • h ^ 2 + h * k := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have f2 : m - (5 * h + k) ^ 2 = (-15 : ℤ) • h ^ 2 + (-5 : ℤ) • (h * k) - t := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    linear_combination ht
  rw [hK4, map_add, map_sub, map_add, map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    hH, e1, e2, e3, e4, f1, f2, map_sub, map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
  simp only [smul_eq_mul]
  ring
