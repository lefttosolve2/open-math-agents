import OMAReductions.R_Erdos393_erdos_393_R1_H2_R1

/-! Step H2: `primorial n ^ k ≤ (4 ^ n) ^ k = (4 ^ k) ^ n`, and `(4 ^ k) ^ n < n !` for all
large `n`. -/

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H2_R1.H2 := by
  intro k
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Nat.eventually_pow_lt_factorial_sub (4 ^ k) 0)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Nat.sub_zero] at h1
  have h2 : primorial n ^ k ≤ (4 ^ k) ^ n := by
    calc primorial n ^ k ≤ (4 ^ n) ^ k := Nat.pow_le_pow_left (primorial_le_four_pow n) k
      _ = (4 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  exact lt_of_le_of_lt h2 h1
