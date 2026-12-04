import OMAStatements.S_mo_248770

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  refine ⟨fun c => ?_, fun l hl => ⟨by positivity, by ring⟩⟩
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_setOf_eq] at hp hq ⊢
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hp1 ha, mul_le_mul_of_nonneg_left hq1 hb]
  · rw [hp2, hq2]
    ring
