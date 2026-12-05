import OMAReductions.R_Erdos78_erdos_78_R2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R2.H1 := by
  intro n k G h s hs
  have hcard : s.card = 2 * k := hs.card_eq
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := s) (n := k) (by omega)
  have hBc : (s \ A).card = k := by
    rw [Finset.card_sdiff_of_subset hA]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := h A (s \ A) hAc hBc Finset.disjoint_sdiff
  rw [Finset.mem_sdiff] at hy
  apply hxy
  refine hs.isClique (hA hx) hy.1 ?_
  rintro rfl
  exact hy.2 hx
