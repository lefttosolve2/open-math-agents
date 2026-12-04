import OMAStatements.S_mo_338752

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨⟨fun h => by linear_combination h 0, fun h z => by linear_combination h⟩, fun ha1 h => ?_,
    fun z w => ⟨?_, ?_⟩⟩
  · have ha' : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have hz : (1 - a) * (t / (1 - a)) = t := by field_simp
    refine ⟨t / (1 - a), by linear_combination (-1 : ℂ) * hz, ?_⟩
    have h2 : (1 - a) * (b * (t / (1 - a)) + u - t / (1 - a)) = 0 := by
      linear_combination -h - (1 - b) * hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha')
  · rw [dist_eq_norm, dist_eq_norm, show a * z + t - (a * w + t) = a * (z - w) by ring, norm_mul, ha, one_mul]
  · rw [dist_eq_norm, dist_eq_norm, show b * z + u - (b * w + u) = b * (z - w) by ring, norm_mul, hb, one_mul]
