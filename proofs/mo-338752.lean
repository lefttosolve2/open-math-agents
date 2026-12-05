import OMAStatements.S_mo_338752

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨⟨fun h => ?_, fun h z => ?_⟩, ?_, ?_⟩
  · linear_combination h 0
  · linear_combination h
  · intro hne h
    refine ⟨-t / (a-1), ?_, ?_⟩
    · field_simp [sub_ne_zero.mpr hne]
      <;> ring
    · field_simp [sub_ne_zero.mpr hne]
      <;> linear_combination h
  · intro z w
    simp [dist_eq_norm, ← mul_sub, ha, hb]
