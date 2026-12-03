import OMAStatements.S_mse_209470

theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn h
  by_cases hn6 : n ≤ 6
  · omega
  · have habc := abc (x ^ n) (y ^ n) (z ^ n) (pow_pos hx n) (pow_pos hy n) (hc.pow n n) h
    have hrad : OMA.S_mse_209470.rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
      unfold OMA.S_mse_209470.rad
      have hmul : x ^ n * y ^ n * z ^ n = (x * y * z) ^ n := by ring
      rw [hmul, Nat.primeFactors_pow (x * y * z) hn.ne']
      exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd (x * y * z))
    have hxz : x ≤ z := by
      by_contra hlt
      have : z ^ n ≤ x ^ n := Nat.pow_le_pow_left (by omega) n
      have : 0 < y ^ n := pow_pos hy n
      omega
    have hyz : y ≤ z := by
      by_contra hlt
      have : z ^ n ≤ y ^ n := Nat.pow_le_pow_left (by omega) n
      have : 0 < x ^ n := pow_pos hx n
      omega
    have hxyz : x * y * z ≤ z ^ 3 := by
      have h1 : x * y ≤ z * z := Nat.mul_le_mul hxz hyz
      calc x * y * z ≤ z * z * z := Nat.mul_le_mul_right z h1
        _ = z ^ 3 := by ring
    have hrad3 : OMA.S_mse_209470.rad (x ^ n * y ^ n * z ^ n) ^ 2 ≤ z ^ 6 := by
      calc OMA.S_mse_209470.rad (x ^ n * y ^ n * z ^ n) ^ 2
          ≤ (z ^ 3) ^ 2 := Nat.pow_le_pow_left (le_trans hrad hxyz) 2
        _ = z ^ 6 := by ring
    have hzn : z ^ 6 * z ^ (n - 6) ≤ z ^ 6 * K := by
      calc z ^ 6 * z ^ (n - 6) = z ^ (6 + (n - 6)) := (pow_add z 6 (n - 6)).symm
        _ = z ^ n := by congr 1; omega
        _ ≤ K * OMA.S_mse_209470.rad (x ^ n * y ^ n * z ^ n) ^ 2 := habc
        _ ≤ K * z ^ 6 := Nat.mul_le_mul_left K hrad3
        _ = z ^ 6 * K := mul_comm K (z ^ 6)
    have hzsub : z ^ (n - 6) ≤ K := Nat.le_of_mul_le_mul_left hzn (pow_pos hz 6)
    have hz2 : 2 ≤ z := by
      by_contra hz1
      have hzeq : z = 1 := by omega
      subst hzeq
      have hx1 : 1 ≤ x ^ n := Nat.one_le_pow n x hx
      have hy1 : 1 ≤ y ^ n := Nat.one_le_pow n y hy
      simp at h
      omega
    have h2pow : 2 ^ (n - 6) ≤ K := le_trans (Nat.pow_le_pow_left hz2 (n - 6)) hzsub
    have hlt := Nat.lt_two_pow_self (n := n - 6)
    omega
