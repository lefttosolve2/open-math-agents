import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R1

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1.H1 := by
  rintro ⟨n, hn4, h⟩
  refine ⟨n, ?_⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨k, hk, hp⟩ := h (B + 1)
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkB : B + 1 ≤ k := le_trans (le_max_left _ _) hk
  have hsq : Squarefree (n + 2 ^ (2 ^ k)) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p pp hdiv
    have hpos : 0 < n + 2 ^ (2 ^ k) := by positivity
    rcases Nat.lt_or_ge p 3 with h3 | h3
    · have hp2 : p = 2 := by
        have := pp.two_le
        omega
      subst hp2
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      have h4 : 2 ^ 2 ∣ 2 ^ (2 ^ k) := pow_dvd_pow 2 h2k
      obtain ⟨c, hc⟩ := h4
      obtain ⟨d, hd⟩ := hdiv
      omega
    · have hd : p ^ 2 ∣ n + 2 ^ (2 ^ k) := by rw [pow_two]; exact hdiv
      exact hp p pp h3 (Nat.le_of_dvd hpos hd) hd
  have hle : k ≤ B := hB (Set.mem_setOf.mpr hsq)
  omega
