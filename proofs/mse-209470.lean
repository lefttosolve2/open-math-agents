import OMAStatements.S_mse_209470

open OMA.S_mse_209470 in
theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn h
  have hn0 : n ≠ 0 := by omega
  have key := abc (x ^ n) (y ^ n) (z ^ n) (by positivity) (by positivity)
    (Nat.Coprime.pow n n hc) h
  have hrad : rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
    rw [show x ^ n * y ^ n * z ^ n = (x * y * z) ^ n by ring]
    unfold rad
    rw [Nat.primeFactors_pow _ hn0]
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have hxz : x < z := by
    have : x ^ n < z ^ n := by
      have : 0 < y ^ n := by positivity
      omega
    exact (Nat.pow_lt_pow_iff_left hn0).mp this
  have hyz : y < z := by
    have : y ^ n < z ^ n := by
      have : 0 < x ^ n := by positivity
      omega
    exact (Nat.pow_lt_pow_iff_left hn0).mp this
  have hxyz : x * y * z < z ^ 3 := by
    have h1 : x * y < z * z := Nat.mul_lt_mul'' hxz hyz
    calc x * y * z < z * z * z := Nat.mul_lt_mul_of_pos_right h1 hz
      _ = z ^ 3 := by ring
  have hz2 : 2 ≤ z := by omega
  have hlt : z ^ n < K * z ^ 6 := by
    calc z ^ n ≤ K * rad (x ^ n * y ^ n * z ^ n) ^ 2 := key
      _ ≤ K * (x * y * z) ^ 2 := by gcongr
      _ < K * (z ^ 3) ^ 2 := by gcongr
      _ = K * z ^ 6 := by ring
  by_contra hcon
  push Not at hcon
  have h2 : K < 2 ^ (n - 6) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
  have h3 : 2 ^ (n - 6) ≤ z ^ (n - 6) := Nat.pow_le_pow_left hz2 _
  have h4 : z ^ n = z ^ (n - 6) * z ^ 6 := by
    rw [← pow_add]; congr 1; omega
  have h5 : K * z ^ 6 < z ^ (n - 6) * z ^ 6 := by
    have : 0 < z ^ 6 := by positivity
    exact Nat.mul_lt_mul_of_pos_right (by omega) this
  omega
