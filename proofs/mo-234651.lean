import OMAStatements.S_mo_234651

open OMA.S_mo_234651

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hdet
  unfold quartic
  have h1 : k * p * (k * s) - k * q * (k * r) = k ^ 2 * (p * s - q * r) := by ring
  rw [h1]
  have hk4 : (k ^ 2 * (p * s - q * r)) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (pow_ne_zero 2 hk) hdet
  have hd2 : (p * s - q * r) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  field_simp [hk4, hd2]
