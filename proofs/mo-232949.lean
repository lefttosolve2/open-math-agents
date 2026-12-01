import OMAStatements.S_mo_232949

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  refine ⟨?_, ?_⟩
  · intro D _ _ a b ha hb h
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hmem : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} := by
      refine ⟨?_, ?_⟩
      · exact Ideal.mul_mem_right b (Ideal.span {a}) (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left (Ideal.span {b}) a (Ideal.subset_span rfl)
    rw [h] at hmem
    exact hab (Ideal.mem_bot.mp hmem)
  · intro R _ _
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro htop
        have hbot_top : (⊥ : Ideal R) = ⊤ := top_le_iff.mp (htop (le_top))
        exact bot_ne_top hbot_top
      · intro I J hIJ
        by_contra hne
        push Not at hne
        obtain ⟨hI, hJ⟩ := hne
        have ha : ∃ a ∈ I, a ≠ 0 := by
          by_contra h0
          push Not at h0
          apply hI
          ext x
          exact ⟨fun hx => Ideal.mem_bot.mpr (h0 x hx), fun hx => by rw [Ideal.mem_bot.mp hx]; exact I.zero_mem⟩
        have hb : ∃ b ∈ J, b ≠ 0 := by
          by_contra h0
          push Not at h0
          apply hJ
          ext x
          exact ⟨fun hx => Ideal.mem_bot.mpr (h0 x hx), fun hx => by rw [Ideal.mem_bot.mp hx]; exact J.zero_mem⟩
        obtain ⟨a, haI, ha0⟩ := ha
        obtain ⟨b, hbJ, hb0⟩ := hb
        apply h a b ha0 hb0
        rw [← le_bot_iff, ← hIJ]
        exact inf_le_inf (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ))
    · intro h a b ha hb hab
      rcases h.2 hab with h1 | h2
      · apply ha
        rw [← Ideal.mem_bot, ← h1]
        exact Ideal.subset_span rfl
      · apply hb
        rw [← Ideal.mem_bot, ← h2]
        exact Ideal.subset_span rfl
