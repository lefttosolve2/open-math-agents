import OMAStatements.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨h1, h2⟩ := hn
    interval_cases n <;> norm_num
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    change a ^ 2 - a + 41 = b ^ 2 - b + 41 at hab
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have ea : (a' + 1) ^ 2 - (a' + 1) = a' ^ 2 + a' := by
      have e : (a' + 1) ^ 2 = a' ^ 2 + a' + (a' + 1) := by ring
      omega
    have eb : (b' + 1) ^ 2 - (b' + 1) = b' ^ 2 + b' := by
      have e : (b' + 1) ^ 2 = b' ^ 2 + b' + (b' + 1) := by ring
      omega
    rw [ea, eb] at hab
    rcases lt_trichotomy a' b' with h | h | h
    · nlinarith
    · rw [h]
    · nlinarith
