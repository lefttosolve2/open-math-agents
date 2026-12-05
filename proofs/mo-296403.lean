import OMAStatements.S_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p h₀ h₁
  let m := min p (1-p)
  have hm : 0 ≤ m := le_min h₀ (sub_nonneg.mpr h₁)
  refine ⟨?_, ?_⟩
  · intro c
    change m ≤ _
    have ht : 1 ≤ |1 - c| + |c| := by
      have ha := abs_add_le (1-c) c
      rwa [sub_add_cancel, abs_one] at ha
    calc
      m = m * 1 := (mul_one m).symm
      _ ≤ m * (|1-c| + |c|) := mul_le_mul_of_nonneg_left ht hm
      _ = m*|1-c| + m*|c| := mul_add _ _ _
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  · by_cases h : p ≤ 1-p
    · exact ⟨0, by simp [min_eq_left h]⟩
    · exact ⟨1, by simp [min_eq_right (le_of_not_ge h)]⟩
