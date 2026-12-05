import OMAReductions.R_oeis_a319506_R1

theorem OMA.solution : OMA.R_oeis_a319506_R1.H3 := by
  intro k p q hk h1 h2 hpq
  subst hpq
  have e1 : OMA.S_oeis_a319506.T (2 * k) = k * (2 * k + 1) := by
    unfold OMA.S_oeis_a319506.T
    rw [show (2 * k) * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring]
    exact Nat.mul_div_cancel_left (k * (2 * k + 1)) (by norm_num)
  have e2 : OMA.S_oeis_a319506.T (2 * k + 2) = (k + 1) * (2 * k + 3) := by
    unfold OMA.S_oeis_a319506.T
    rw [show (2 * k + 2) * (2 * k + 2 + 1) = 2 * ((k + 1) * (2 * k + 3)) by ring]
    exact Nat.mul_div_cancel_left ((k + 1) * (2 * k + 3)) (by norm_num)
  rw [e1] at h1
  rw [e2] at h2
  have h3 : 3 * (k * (2 * k + 1) + 1) ≤ 2 * ((k + 1) * (2 * k + 3)) := by omega
  nlinarith only [h3, hk, Nat.mul_le_mul hk hk]
