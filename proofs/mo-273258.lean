import OMAStatements.S_mo_273258
theorem OMA.solution : type_of% @OMA.S_mo_273258.main := fun k h =>
  ⟨fun P h => ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩,
   by field_simp; ring,
   fun P Q h i => (div_lt_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith),
   fun ε hε => ⟨k / ε, fun P hP => (lt_div_iff₀ (by linarith [div_pos h hε])).2 (by nlinarith [(div_le_iff₀ hε).1 hP])⟩⟩
