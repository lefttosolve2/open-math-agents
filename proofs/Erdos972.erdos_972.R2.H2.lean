import OMAReductions.R_Erdos972_erdos_972_R2

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H2 := by
  intro h α h1 h2
  obtain ⟨S, hS, hP⟩ := h α h1 h2
  have hfl : ∀ pq ∈ S, pq.2 = ⌊α * pq.1⌋₊ := by
    intro pq hpq
    obtain ⟨_, _, h3, h4⟩ := hP pq hpq
    have h0 : (0:ℝ) ≤ α * pq.1 := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    exact ((Nat.floor_eq_iff h0).2 ⟨h3, h4⟩).symm
  refine ⟨S, hS, fun pq hpq => ⟨⟨(hP pq hpq).1, ?_⟩, hfl pq hpq⟩⟩
  rw [← hfl pq hpq]
  exact (hP pq hpq).2.1
