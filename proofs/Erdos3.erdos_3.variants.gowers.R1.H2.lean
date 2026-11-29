import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1

-- Step Erdos3.erdos_3.variants.gowers.R1.H2: hypothesis H2 of reduction Erdos3.erdos_3.variants.gowers.R1
-- Shorter proof (the first solve keeps its credit). Adapted from @harrisonsmoove's proof of
-- Erdos142.erdos_142.variants.lower.R4.H1.R7.H1: the first k terms of an l-term progression
-- (d is not 0, as it has at least two points) form a k-term progression, so a k-AP-free set is l-AP-free.

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1.H2 := by
  intro k l N hk hkl
  refine csSup_le' ?_
  rintro _ ⟨S, hS, f, rfl⟩
  refine le_csSup ⟨N, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩ ⟨S, hS, ?_, rfl⟩
  rintro t ht ⟨a, d, hc, rfl⟩
  by_contra h1
  have hd : d ≠ 0 := by
    rintro rfl
    exact h1 (hc ▸ Set.encard_le_one_iff.2 (by rintro _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; simp))
  have := f _ (by rintro _ ⟨n, hn, rfl⟩; exact ht ⟨n, by exact_mod_cast lt_of_lt_of_le hn hkl, by simp⟩)
    ⟨a, d, by
      show Set.encard _ = _
      rw [Set.InjOn.encard_image (fun x _ y _ h => by simpa [hd] using h), ← Finset.coe_range,
        Set.encard_coe_eq_coe_finsetCard, Finset.card_range],
      (by ext; simp : (fun n => a + n * d) '' Set.Iio k = _)⟩
  norm_num at this
  omega
