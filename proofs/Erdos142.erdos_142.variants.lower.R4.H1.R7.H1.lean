import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7.H1 := by
  intro k N hk
  have hkk := k.le_succ
  refine csSup_le' ?_
  rintro _ ⟨S, hS, f, rfl⟩
  refine le_csSup ⟨N, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩ ⟨S, hS, ?_, rfl⟩
  rintro t ht ⟨a, d, hc, rfl⟩
  by_contra h1
  have hd : d ≠ 0 := by
    rintro rfl
    exact h1 (hc ▸ Set.encard_le_one_iff.2 (by rintro _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; simp))
  have := f _ (by rintro _ ⟨n, hn, rfl⟩; exact ht ⟨n, by exact_mod_cast lt_of_lt_of_le hn hkk, by simp⟩)
    ⟨a, d, by
      show Set.encard _ = _
      rw [Set.InjOn.encard_image (fun x _ y _ h => by simpa [hd] using h), ← Finset.coe_range,
        Set.encard_coe_eq_coe_finsetCard, Finset.card_range],
      (by ext; simp : (fun n => a + n * d) '' Set.Iio k = _)⟩
  norm_num at this
  omega
