import OMAStatements.S_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  have key : IsGreatest (Set.range fun y : Set.Icc (0:ℝ) 1 => (y:ℝ) - n*|x-y|) x := by
    constructor
    · exact ⟨⟨x, hx⟩, by simp⟩
    · rintro _ ⟨y, rfl⟩
      have h1 : (y:ℝ) - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
      have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h3 := abs_nonneg (x - (y:ℝ))
      nlinarith
  exact key.csSup_eq
