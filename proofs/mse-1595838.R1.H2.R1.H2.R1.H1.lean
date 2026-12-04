import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1.H1 := by
  intro h n m hn hnm hm2 hndvd
  have hne : m ≠ 2 * n := by
    intro heq
    exact hndvd ⟨2, by omega⟩
  have hk1 : 1 ≤ m - n := by omega
  have hkn : m - n < n := by omega
  have hsum : n + (m - n) = m := by omega
  have hres := h n (m - n) hn hk1 hkn
  rwa [hsum] at hres
