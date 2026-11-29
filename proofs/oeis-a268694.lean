import OMAStatements.S_oeis_a268694

theorem OMA.solution : type_of% @OMA.S_oeis_a268694.main := by
  refine ⟨fun H n hn h1 => ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨hodd, h255, hno⟩ := hn
  by_cases h5 : n ≤ 5
  · interval_cases n
    · exact absurd hodd (by decide)
    · exact ⟨2, 0, by norm_num, by norm_num⟩
    · exact absurd hodd (by decide)
    · exact ⟨3, 1, by norm_num, by norm_num⟩
  · have hA : ¬ OMA.S_oeis_a268694.inA156695 n := fun h => h255 (H n h (by omega))
    have hex : ∃ p a b : ℕ, p.Prime ∧ 0 < a ∧ 0 < b ∧ n = p + 2 ^ a + 2 ^ b := by
      by_contra hc
      exact hA ⟨hodd, hc⟩
    obtain ⟨p, a, b, hp, ha, hb, e⟩ := hex
    rcases lt_trichotomy a b with h | h | h
    · exact absurd ⟨p, a, b, hp, ha, h, e⟩ hno
    · subst h
      exact ⟨p, a + 1, hp, by rw [e, pow_succ]; omega⟩
    · exact absurd ⟨p, b, a, hp, hb, h, by rw [e]; ring⟩ hno
