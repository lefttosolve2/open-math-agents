import OMAStatements.S_mo_440451

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  refine ⟨fun a b hab => ?_, fun a => by push_cast; simp⟩
  have h1 : (1:ℝ) ≤ |(a:ℝ) - b| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hab)
  linarith
