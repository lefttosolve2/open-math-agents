import OMAStatements.S_opg_circular_choosability_of_planar_graphs

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  refine ⟨fun p L hL => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (show 0 < (L 0).card by have := hL 0; omega)
    obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (show 0 < (L 1 \ {c0}).card by have := Finset.le_card_sdiff {c0} (L 1); have := Finset.card_singleton c0; have := hL 1; omega)
    obtain ⟨c2, hc2⟩ := Finset.card_pos.mp (show 0 < (L 2 \ {c0, c1}).card by have := Finset.le_card_sdiff {c0, c1} (L 2); have := Finset.card_insert_le c0 {c1}; have := Finset.card_singleton c1; have := hL 2; omega)
    obtain ⟨c3, hc3⟩ := Finset.card_pos.mp (show 0 < (L 3 \ {c0, c1, c2}).card by have := Finset.le_card_sdiff {c0, c1, c2} (L 3); have := Finset.card_insert_le c0 {c1, c2}; have := Finset.card_insert_le c1 {c2}; have := Finset.card_singleton c2; have := hL 3; omega)
    obtain ⟨h1, h1'⟩ := Finset.mem_sdiff.mp hc1; obtain ⟨h2, h2'⟩ := Finset.mem_sdiff.mp hc2; obtain ⟨h3, h3'⟩ := Finset.mem_sdiff.mp hc3
    rw [Finset.mem_singleton] at h1'
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h2'
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at h3'
    refine ⟨![c0, c1, c2, c3], fun v => by fin_cases v <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h1' hij).elim | exact (h1' hij.symm).elim | exact (h2'.1 hij).elim | exact (h2'.1 hij.symm).elim | exact (h2'.2 hij).elim | exact (h2'.2 hij.symm).elim | exact (h3'.1 hij).elim | exact (h3'.1 hij.symm).elim | exact (h3'.2.1 hij).elim | exact (h3'.2.1 hij.symm).elim | exact (h3'.2.2 hij).elim | exact (h3'.2.2 hij.symm).elim
  · have h := Fintype.card_le_of_injective c hc; rw [Fintype.card_fin, Fintype.card_fin] at h; omega
