import OMAReductions.R_opg_domination_in_cubic_graphs_R1

-- Credit: @dogaozden

theorem OMA.R_opg_domination_in_cubic_graphs_R1.H1_holds :
    OMA.R_opg_domination_in_cubic_graphs_R1.H1 := by
  intro V _ _ G _ _ _ hH
  obtain ⟨m, c, hc, hadj⟩ := hH
  have hcard : Fintype.card V = m + 1 := by
    rw [← Fintype.card_congr (Equiv.ofBijective c hc)]; simp
  refine ⟨(Finset.univ.filter (fun i : Fin (m + 1) => i.val % 3 = 0)).image c, ?_, ?_⟩
  · intro v
    obtain ⟨i, rfl⟩ := hc.2 v
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with h | h | h
    · left
      exact Finset.mem_image.2 ⟨i, by simp [h], rfl⟩
    · right
      have hi1 : 1 ≤ i.val := by omega
      let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
      have hlt : j < Fin.last m := by
        rw [Fin.lt_iff_val_lt_val]; simp only [j, Fin.val_last]; omega
      have hj : j + 1 = i := by
        ext; rw [Fin.val_add_one_of_lt hlt]; simp only [j]; omega
      refine ⟨c j, Finset.mem_image.2 ⟨j, ?_, rfl⟩, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]; omega
      · have := hadj j
        rw [hj] at this
        exact this.symm
    · right
      by_cases hl : i = Fin.last m
      · refine ⟨c 0, Finset.mem_image.2 ⟨0, by simp, rfl⟩, ?_⟩
        have := hadj i
        rw [hl, Fin.last_add_one] at this
        rw [hl]
        exact this
      · have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hl
        refine ⟨c (i + 1), Finset.mem_image.2 ⟨i + 1, ?_, rfl⟩, hadj i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.val_add_one_of_lt hlt]; omega
  · rw [hcard]
    calc _ ≤ (Finset.univ.filter (fun i : Fin (m + 1) => i.val % 3 = 0)).card :=
          Finset.card_image_le
      _ ≤ (Finset.range ((m + 1 + 2) / 3)).card := by
          apply Finset.card_le_card_of_injOn (fun i : Fin (m + 1) => i.val / 3)
          · intro i hi
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_setOf_eq, Finset.mem_coe, Finset.coe_range, Set.mem_Iio,
              Finset.mem_range] at hi ⊢
            have := i.isLt
            omega
          · intro i hi j hj h
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_setOf_eq, Finset.mem_coe] at hi hj h
            ext
            omega
      _ = (m + 1 + 2) / 3 := Finset.card_range _
