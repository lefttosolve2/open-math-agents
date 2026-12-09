import OMAStatements.S_mo_354943
-- Credit: @lennyRug

theorem OMA.solution : type_of% @OMA.S_mo_354943.main := by
  refine ⟨fun t s => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, z, h1, hx, hy, hz⟩
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · norm_num at h
      · exact h
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp hy with h | h
      · norm_num at h
      · exact h
    subst hx0 hy0
    have ht : t = -3 * z ^ 2 := by linear_combination hz
    have hs : s = 2 * z ^ 3 := by rw [ht] at h1; linear_combination h1
    rw [ht, hs]
    ring
  · intro h
    by_cases ht : t = 0
    · subst ht
      have hs : s = 0 := by
        have : s ^ 2 = 0 := by linear_combination h / 27
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      subst hs
      exact ⟨0, 0, 0, by ring, by ring, by ring, by ring⟩
    · refine ⟨0, 0, -3 * s / (2 * t), ?_, by ring, by ring, ?_⟩
      · field_simp
        linear_combination (-s) * h
      · field_simp
        linear_combination h
  · intro u v w h
    have hw : w = -u - v := by linear_combination h
    subst hw
    ring
