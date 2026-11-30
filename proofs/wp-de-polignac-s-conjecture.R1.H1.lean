import OMAReductions.R_wp_de_polignac_s_conjecture_R1

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn hev
  obtain ⟨k, rfl⟩ := hev
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨p, hMp, hodd, hp, hpk, hj⟩ := h k (by omega) (M + 1)
  refine ⟨p, ⟨hp, by rwa [← two_mul], ?_⟩, by omega⟩
  intro q hpq hqp hq
  rcases hq.eq_two_or_odd with h2 | h2
  · have := hp.two_le
    omega
  · apply hj ((q - p) / 2) (by omega) (by omega)
    have : p + 2 * ((q - p) / 2) = q := by omega
    rwa [this]
