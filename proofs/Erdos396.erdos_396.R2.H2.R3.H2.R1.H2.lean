import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H2
-- Credit: @dogaozden
-- p^2 <= p^j <= 2 (n mod p^j) <= 2 n, and 2 n = 2 q p^j + 2 r with 2 r >= p^j gives 2 n / p^j >= 2 q + 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H2 := by
  intro n p j hp hj h
  have hp2 : 2 ≤ p := hp.two_le
  have hP : 0 < p ^ j := pow_pos hp.pos j
  have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hdm : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  refine ⟨?_, ?_⟩
  · have hpj : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
    omega
  · have key : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by
      have e : (2 * (n / p ^ j) + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
      rw [e]
      omega
    have := (Nat.le_div_iff_mul_le hP).mpr key
    omega
