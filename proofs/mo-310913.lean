import OMAStatements.S_mo_310913

open OMA.S_mo_310913

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  constructor
  · rintro a b c d ⟨ha,hb,hc,hd,h₁,h₂,h₃,h₄⟩
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hD
  · by_cases h : p ≤ 1/2
    · refine ⟨p,1/2-p,0,1/2,?_,?_⟩
      · unfold coupling
        exact ⟨hp,by linarith,by norm_num,by norm_num,by ring,by ring,by ring,by ring⟩
      · rw [abs_of_nonpos (by linarith : p-1/2 ≤ 0)]
        ring
    · have hh : 1/2 ≤ p := le_of_lt (lt_of_not_ge h)
      refine ⟨1/2,0,p-1/2,1-p,?_,?_⟩
      · unfold coupling
        exact ⟨by norm_num,by norm_num,by linarith,by linarith,by ring,by ring,by ring,by ring⟩
      · rw [abs_of_nonneg (by linarith : 0 ≤ p-1/2)]
        ring
