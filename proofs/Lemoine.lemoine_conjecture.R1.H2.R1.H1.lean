import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1
-- Step Lemoine.lemoine_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Lemoine.lemoine_conjecture.R1.H2.R1
-- Credit: @ehsanmok
-- Write n = 2k + 1 with k >= 5001; the hypothesis gives a prime q < k with p = 2(k - q) + 1 prime, and p + 2q = n.

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1.H1 := by
  intro h n hn hodd
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨q, -, hqk, hq, hp⟩ := h k (by omega)
  exact ⟨2 * (k - q) + 1, q, hp, hq, by omega⟩
