import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1.H1 := by
  intro h n m hn hnm hm hndvd
  have hne : m ≠ 2 * n := by
    rintro rfl
    exact hndvd ⟨2, by ring⟩
  have hk := h n (m - n) hn (by omega) (by omega)
  have heq : n + (m - n) = m := by omega
  rw [heq] at hk
  exact hk
