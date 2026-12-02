import OMAReductions.R_wp_de_polignac_s_conjecture_R1

-- Step wp-de-polignac-s-conjecture.R1.H1: hypothesis H1 of reduction wp-de-polignac-s-conjecture.R1
-- Credit: @ryanchard
-- H1: the odd-half-gap witness form implies infinitude of prime pairs with gap n.
-- Proof: take k = n / 2; even interior numbers exceed p ≥ 3 so are composite,
-- odd interior numbers are p + 2j with 1 ≤ j < k.

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn hev
  obtain ⟨k, hk⟩ := hev
  have hk1 : 1 ≤ k := by omega
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨p, hMp, hodd, hp, hp2, hint⟩ := h k hk1 (M + 1)
  refine ⟨p, ⟨hp, ?_, ?_⟩, by omega⟩
  · have : p + n = p + 2 * k := by omega
    rw [this]; exact hp2
  · intro q hpq hqn hq
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 3 with h3 | h3
      · interval_cases p <;> simp_all
      · exact h3
    rcases Nat.even_or_odd q with he | ho
    · have h2 : q = 2 := (hq.even_iff).mp he
      omega
    · obtain ⟨m, hm⟩ := ho
      have hj : q = p + 2 * ((q - p) / 2) := by omega
      apply hint ((q - p) / 2) (by omega) (by omega)
      rw [← hj]; exact hq
