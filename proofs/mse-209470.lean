import OMAStatements.S_mse_209470

theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn h
  by_contra hcon
  push_neg at hcon
  have hxz : x < z := by
    have : x ^ n < z ^ n := by rw [← h]; have := pow_pos hy n; omega
    exact lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) this
  have hyz : y < z := by
    have : y ^ n < z ^ n := by rw [← h]; have := pow_pos hx n; omega
    exact lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) this
  have hz2 : 2 ≤ z := by omega
  have key := abc (x ^ n) (y ^ n) (z ^ n) (pow_pos hx n) (pow_pos hy n) (Nat.Coprime.pow n n hc) h
  have hr : OMA.S_mse_209470.rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
    have e : x ^ n * y ^ n * z ^ n = (x * y * z) ^ n := by ring
    rw [e]
    unfold OMA.S_mse_209470.rad
    rw [Nat.primeFactors_pow _ hn.ne']
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have h2 : x * y * z ≤ z ^ 3 := by
    have : x * y * z ≤ z * z * z := Nat.mul_le_mul (Nat.mul_le_mul hxz.le hyz.le) le_rfl
    simpa [pow_three, mul_assoc] using this
  have h1 : z ^ n ≤ K * z ^ 6 := by
    calc z ^ n ≤ K * OMA.S_mse_209470.rad (x ^ n * y ^ n * z ^ n) ^ 2 := key
      _ ≤ K * (z ^ 3) ^ 2 := by gcongr; exact hr.trans h2
      _ = K * z ^ 6 := by ring
  have h3 : z ^ (K + 6) ≤ z ^ n := Nat.pow_le_pow_right (by omega) hcon
  have h4 : 2 ^ K ≤ z ^ K := Nat.pow_le_pow_left hz2 K
  have h5 : K < 2 ^ K := Nat.lt_two_pow_self
  have h6 : z ^ K * z ^ 6 ≤ K * z ^ 6 := by rw [← pow_add]; exact h3.trans h1
  have h7 := Nat.le_of_mul_le_mul_right h6 (by positivity)
  omega
