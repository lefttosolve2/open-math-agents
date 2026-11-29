import OMAStatements.S_mo_79055

theorem OMA.solution : type_of% @OMA.S_mo_79055.main := by
  intro F _ h2 hiso a ha c hc
  obtain ⟨x, y, z, w, hne, heq⟩ := hiso a (-c) ha (neg_ne_zero.mpr hc)
  have hrel : x ^ 2 + a * y ^ 2 = c * (z ^ 2 + a * w ^ 2) := by
    linear_combination heq
  by_cases hd : z ^ 2 + a * w ^ 2 = 0
  · have hxy : x ^ 2 + a * y ^ 2 = 0 := by
      rw [hrel, hd, mul_zero]
    have hex : ∃ u v : F, v ≠ 0 ∧ u ^ 2 + a * v ^ 2 = 0 := by
      by_cases hy : y = 0
      · by_cases hw : w = 0
        · exfalso
          have hx : x = 0 := by
            have : x ^ 2 = 0 := by simpa [hy] using hxy
            exact sq_eq_zero_iff.mp this
          have hz : z = 0 := by
            have : z ^ 2 = 0 := by simpa [hw] using hd
            exact sq_eq_zero_iff.mp this
          exact hne ⟨hx, hy, hz, hw⟩
        · exact ⟨z, w, hw, hd⟩
      · exact ⟨x, y, hy, hxy⟩
    obtain ⟨u, v, hv, huv⟩ := hex
    have hu : u ≠ 0 := by
      intro hu0
      have : a * v ^ 2 = 0 := by simpa [hu0] using huv
      rcases mul_eq_zero.mp this with h | h
      · exact ha h
      · exact hv (sq_eq_zero_iff.mp h)
    refine ⟨(c + 1) / 2, (c - 1) * v / (2 * u), ?_⟩
    have h2u : (2 : F) * u ≠ 0 := mul_ne_zero h2 hu
    field_simp [h2, h2u]
    linear_combination (c - 1) ^ 2 * huv
  · refine ⟨(x * z + a * y * w) / (z ^ 2 + a * w ^ 2),
      (y * z - x * w) / (z ^ 2 + a * w ^ 2), ?_⟩
    field_simp [hd]
    linear_combination (z ^ 2 + a * w ^ 2) * hrel
