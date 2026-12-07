import OMAStatements.S_mo_232949

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  constructor
  · intro D _ _ a b ha hb hbot
    have hmem : a * b ∈ Ideal.span ({a} : Set D) ⊓ Ideal.span ({b} : Set D) := by
      refine ⟨Ideal.mem_span_singleton.mpr (dvd_mul_right a b),
              Ideal.mem_span_singleton.mpr (dvd_mul_left b a)⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact mul_ne_zero ha hb hmem
  · intro R _ _
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hmax
        have hle : (⊤ : Ideal R) ≤ (⊥ : Ideal R) := hmax le_top
        obtain ⟨x, y, hxy⟩ := exists_pair_ne R
        have hx : x = 0 := Ideal.mem_bot.mp (hle (Submodule.mem_top : x ∈ (⊤ : Ideal R)))
        have hy : y = 0 := Ideal.mem_bot.mp (hle (Submodule.mem_top : y ∈ (⊤ : Ideal R)))
        exact hxy (hx.trans hy.symm)
      · intro I J hIJ
        by_contra hne
        have hI : I ≠ ⊥ := fun hbot => hne (Or.inl hbot)
        have hJ : J ≠ ⊥ := fun hbot => hne (Or.inr hbot)
        obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
        obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff J).mp hJ
        have hle : Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R) ≤ I ⊓ J :=
          inf_le_inf (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
                     (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ))
        rw [hIJ] at hle
        exact h a b ha0 hb0 (le_bot_iff.mp hle)
    · intro hIrr a b ha hb hbot
      rcases hIrr.2 hbot with h1 | h2
      · have : a ∈ (⊥ : Ideal R) := h1 ▸ Ideal.subset_span (Set.mem_singleton a)
        exact ha (Ideal.mem_bot.mp this)
      · have : b ∈ (⊥ : Ideal R) := h2 ▸ Ideal.subset_span (Set.mem_singleton b)
        exact hb (Ideal.mem_bot.mp this)
