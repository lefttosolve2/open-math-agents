import OMAStatements.S_mo_232949

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  refine ⟨?_, ?_⟩
  · intro D _ _ a b ha hb h
    have hmem : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mul_mem_right b _ (Ideal.mem_span_singleton_self a),
        Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self b)⟩
    rw [h, Ideal.mem_bot] at hmem
    exact mul_ne_zero ha hb hmem
  · intro R _ _
    constructor
    · intro h
      refine ⟨fun htop => ?_, ?_⟩
      · exact top_ne_bot (le_antisymm (htop le_top) bot_le)
      · intro I J hIJ
        by_contra hne
        simp only [not_or] at hne
        obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
        obtain ⟨b, hbJ, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.2
        apply h a b ha hb
        rw [eq_bot_iff, ← hIJ]
        exact inf_le_inf ((Ideal.span_singleton_le_iff_mem I).2 haI)
          ((Ideal.span_singleton_le_iff_mem J).2 hbJ)
    · intro h a b ha hb hab
      rcases h.2 hab with h1 | h1
      · exact ha (Ideal.span_singleton_eq_bot.1 h1)
      · exact hb (Ideal.span_singleton_eq_bot.1 h1)
