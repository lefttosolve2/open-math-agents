import OMAStatements.S_mo_484326

open OMA.S_mo_484326

theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro h
    refine ⟨fun t => g (0, t), hg.comp (continuous_const.prodMk continuous_id).continuousOn ?_, ?_⟩
    · exact fun t ht => ⟨le_rfl, ht.1, ht.2⟩
    · intro s t hs hst ht
      have he := h 0 s t le_rfl hs hst ht
      change g (s,t) = g (0,t) - g (0,s)
      calc
        g (s,t) = g (0,t) - g (0,s) - (g (0,t) - g (0,s) - g (s,t)) := by abel
        _ = _ := by rw [he, sub_zero]
  · rintro ⟨f, _, hf⟩ s u t hs hsu hut ht
    rw [hf s t hs (hsu.trans hut) ht, hf s u hs hsu (hut.trans ht), hf u t (hs.trans hsu) hut ht]
    abel
