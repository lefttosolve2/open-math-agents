import OMAStatements.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · exact ⟨⟨1, 1⟩, rfl, by norm_num [Zsqrtd.norm]⟩
  · intro ⟨a, b⟩ h
    simp only [Zsqrtd.norm_def] at h
    have ha : a = 3 * (a / 3) + a % 3 := by omega
    have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hlin : a * a - 3 * b * b =
        3 * (3 * (a / 3) * (a / 3) + 2 * (a / 3) * (a % 3) - b * b) + (a % 3) * (a % 3) := by
      conv_lhs => rw [ha]
      ring
    rcases hmod with h0 | h1 | h2
    · rw [h0] at hlin; omega
    · rw [h1] at hlin; omega
    · rw [h2] at hlin; omega
