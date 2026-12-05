import OMAStatements.S_mo_310913

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  constructor
  · intro a b c d hcoupling
    rcases hcoupling with ⟨_, hb, hc, _, hab, _, hac, _⟩
    apply mul_le_mul_of_nonneg_left _ hD
    apply abs_le.mpr
    constructor <;> linarith
  · by_cases h : 1 / 2 ≤ p
    · refine ⟨1 / 2, 0, p - 1 / 2, 1 - p, ?_, ?_⟩
      · exact ⟨by norm_num, le_rfl, sub_nonneg.mpr h, sub_nonneg.mpr hp1,
          by ring, by ring, by ring, by ring⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h), zero_add]
    · have hpHalf : p ≤ 1 / 2 := le_of_not_ge h
      refine ⟨p, 1 / 2 - p, 0, 1 / 2, ?_, ?_⟩
      · exact ⟨hp, sub_nonneg.mpr hpHalf, le_rfl, by norm_num,
          by ring, by ring, by ring, by ring⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hpHalf), add_zero, neg_sub]
