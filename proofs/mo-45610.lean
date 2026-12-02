import OMAStatements.S_mo_45610

theorem OMA.solution : type_of% @OMA.S_mo_45610.main := by
  intro R M N _ _ _ _ _ _ _ f
  rcases eq_bot_or_eq_top (LinearMap.ker f) with hker | hker
  · rcases eq_bot_or_eq_top (LinearMap.range f) with hrange | hrange
    · exact Or.inr (LinearMap.range_eq_bot.mp hrange)
    · exact Or.inl ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
  · exact Or.inr (LinearMap.ker_eq_top.mp hker)
