import OMAStatements.S_mse_209470

open OMA.S_mse_209470

theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn h
  have hxz : x < z := by
    by_contra hno
    have hp := Nat.pow_le_pow_left (by omega : z ≤ x) n
    have hy' := pow_pos hy n
    omega
  have hyz : y < z := by
    by_contra hno
    have hp := Nat.pow_le_pow_left (by omega : z ≤ y) n
    have hx' := pow_pos hx n
    omega
  have hz2 : 2 ≤ z := by omega
  have hr : rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
    unfold rad
    rw [← mul_pow, ← mul_pow, Nat.primeFactors_pow _ (by omega : n ≠ 0)]
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have ha := abc (x ^ n) (y ^ n) (z ^ n) (pow_pos hx _) (pow_pos hy _)
    ((hc.pow_left n).pow_right n) h
  have hprod : x * y * z < z ^ 3 := by
    calc
      x * y * z < z * z * z := by gcongr
      _ = z ^ 3 := by ring
  have hsq : (x * y * z) ^ 2 < z ^ 6 := by
    calc
      (x * y * z) ^ 2 < (z ^ 3) ^ 2 := by gcongr
      _ = z ^ 6 := by ring
  have hu : z ^ n < K * z ^ 6 := by
    calc
      z ^ n ≤ K * rad (x ^ n * y ^ n * z ^ n) ^ 2 := ha
      _ ≤ K * (x * y * z) ^ 2 := by gcongr
      _ < K * z ^ 6 := Nat.mul_lt_mul_of_pos_left hsq hK
  by_contra hno
  have hkpow : K ≤ z ^ K := by
    calc
      K ≤ 2 ^ K := (Nat.lt_pow_self (by decide : 1 < 2)).le
      _ ≤ z ^ K := Nat.pow_le_pow_left hz2 K
  have hl : K * z ^ 6 ≤ z ^ n := by
    calc
      K * z ^ 6 ≤ z ^ K * z ^ 6 := Nat.mul_le_mul_right _ hkpow
      _ = z ^ (K + 6) := by rw [pow_add]
      _ ≤ z ^ n := by gcongr; omega
  omega
