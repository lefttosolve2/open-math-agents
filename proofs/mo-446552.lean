import OMAStatements.S_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  have hbound : ∀ y : Set.Icc (0 : ℝ) 1, (y : ℝ) - (n : ℝ) * |x - (y : ℝ)| ≤ x := by
    rintro ⟨y, _⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul : |x - y| ≤ (n : ℝ) * |x - y| :=
      le_mul_of_one_le_left (abs_nonneg _) hn1
    have hle : y - x ≤ |x - y| := by
      rw [abs_sub_comm]
      exact le_abs_self (y - x)
    linarith
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y, rfl⟩
    exact hbound y
  · refine le_csSup ⟨x, ?_⟩ ⟨⟨x, hx⟩, by simp⟩
    rintro _ ⟨y, rfl⟩
    exact hbound y
