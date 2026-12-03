import OMAStatements.S_mo_232949

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  refine ⟨?_, ?_⟩
  · intro D _ _ a b ha hb h
    have hab : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mem_span_singleton.mpr (dvd_mul_right a b), Ideal.mem_span_singleton.mpr (dvd_mul_left b a)⟩
    rw [h, Ideal.mem_bot] at hab
    exact mul_ne_zero ha hb hab
  · intro R _ _
    constructor
    · intro h
      refine ⟨fun hmax => ?_, fun I J hIJ => ?_⟩
      · have : (⊥ : Ideal R) = ⊤ := hmax.eq_top
        exact bot_ne_top this
      · by_contra hne
        push_neg at hne
        obtain ⟨hI, hJ⟩ := hne
        obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        obtain ⟨b, hbJ, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
        apply h a b ha hb
        rw [eq_bot_iff, ← hIJ]
        exact inf_le_inf ((Ideal.span_singleton_le_iff_mem I).mpr haI)
          ((Ideal.span_singleton_le_iff_mem J).mpr hbJ)
    · intro h a b ha hb hab
      rcases h.2 hab with h1 | h1
      · exact ha (Ideal.span_singleton_eq_bot.mp h1)
      · exact hb (Ideal.span_singleton_eq_bot.mp h1)
