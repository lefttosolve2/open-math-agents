import OMAStatements.S_mse_903936

open OMA.S_mse_903936

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V precedence duration deadline v lo hi hlo hhi hbound delay
  constructor
  · rintro ⟨s, hs, hEq⟩
    obtain ⟨h1, h2⟩ := hbound s hs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hd0, hd1⟩
    by_cases hgap : hi v = lo v
    · exact ⟨lo, hlo, by linarith⟩
    · have hlo_le_hi : lo v ≤ hi v := (hbound hi hhi).1
      have hpos : 0 < hi v - lo v := sub_pos.2 (lt_of_le_of_ne hlo_le_hi (Ne.symm hgap))
      let t : ℝ := delay / (hi v - lo v)
      have ht0 : 0 ≤ t := div_nonneg hd0 (le_of_lt hpos)
      have ht1 : t ≤ 1 := (div_le_one hpos).2 hd1
      have h1t : 0 ≤ 1 - t := by linarith
      refine ⟨fun u => (1 - t) * lo u + t * hi u, ⟨?_, ?_⟩, ?_⟩
      · intro u
        obtain ⟨hlo0, hloD⟩ := hlo.1 u
        obtain ⟨hhi0, hhiD⟩ := hhi.1 u
        exact ⟨by nlinarith, by nlinarith⟩
      · intro u w hprec
        have h1 := hlo.2 u w hprec
        have h2 := hhi.2 u w hprec
        nlinarith
      · dsimp only [t]
        have hne : hi v - lo v ≠ 0 := ne_of_gt hpos
        field_simp
        ring
