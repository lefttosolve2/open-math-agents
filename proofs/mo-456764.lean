import OMAStatements.S_mo_456764

lemma mo456764_zmod12 : ∀ u : ZMod 12, u^2*(u^2-1)=0 := by
  decide +kernel

lemma mo456764_zmod120 : ∀ u : ZMod 120, u^3*(u^4-1)=0 := by
  decide +kernel

lemma mo456764_dvd12 (a : ℤ) : (12 : ℤ) ∣ a^2*(a^2-1) := by
  have hz := mo456764_zmod12 (a : ZMod 12)
  have hcast : ((a^2*(a^2-1) : ℤ) : ZMod 12) = 0 := by
    simpa using hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

lemma mo456764_dvd120 (a : ℤ) : (120 : ℤ) ∣ a^3*(a^4-1) := by
  have hz := mo456764_zmod120 (a : ZMod 120)
  have hcast : ((a^3*(a^4-1) : ℤ) : ZMod 120) = 0 := by
    simpa using hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  interval_cases k
  · obtain ⟨n, hn⟩ := mo456764_dvd12 a
    use n
    have hnq : (a : ℚ)^2*((a : ℚ)^2 - 1) = 12*(n : ℚ) := by
      exact_mod_cast hn
    rw [hnq]
    norm_num [bernoulli_two]
    ring_nf
  · obtain ⟨n, hn⟩ := mo456764_dvd120 a
    use -n
    have hnq : (a : ℚ)^3*((a : ℚ)^4 - 1) = 120*(n : ℚ) := by
      exact_mod_cast hn
    have hb4 : bernoulli 4 = -1/30 := by decide +kernel
    rw [hnq, hb4]
    ring_nf
    norm_num
