import OMAStatements.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  refine ⟨⟨⟨1, 1⟩, rfl, by norm_num [Zsqrtd.norm]⟩, ?_⟩
  rintro ⟨a, b⟩ h
  have h' : a ^ 2 - 3 * b ^ 2 = -1 := by
    dsimp [Zsqrtd.norm] at h
    linear_combination h
  have hmod : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
    let q := a / 3
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases ha with h0 | h1 | h2
    · left
      have : a ^ 2 = 3 * (3 * q ^ 2) := by
        have haq : a = 3 * q := by omega
        rw [haq]; ring
      omega
    · right
      have : a ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by
        have haq : a = 3 * q + 1 := by omega
        rw [haq]; ring
      omega
    · right
      have : a ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by
        have haq : a = 3 * q + 2 := by omega
        rw [haq]; ring
      omega
  omega
