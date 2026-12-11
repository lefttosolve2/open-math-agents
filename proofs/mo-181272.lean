import OMAStatements.S_mo_181272

open OMA.S_mo_181272

theorem OMA.solution : type_of% @OMA.S_mo_181272.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hp
    simp only [Set.mem_setOf_eq, clemens] at hp ⊢
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 4 * hp + ((a - b') ^ 2 + (a' + b) ^ 2) * hI
  · rintro ⟨⟨a1, b1⟩, ⟨a1', b1'⟩⟩ _ ⟨⟨a2, b2⟩, ⟨a2', b2'⟩⟩ _ h
    simp only [clemens, Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2' : a1 - b1' = a2 - b2' := mul_left_cancel₀ hI h2
    have h4' : a1' + b1 = a2' + b2 := mul_left_cancel₀ hI h4
    ext <;> dsimp
    · linear_combination (h1 + h2') / 2
    · linear_combination (h4' - h3) / 2
    · linear_combination (h3 + h4') / 2
    · linear_combination (h1 - h2') / 2
  · rintro ⟨⟨w, x⟩, ⟨y, z⟩⟩ hq
    simp only [Set.mem_setOf_eq] at hq
    refine ⟨(((w - Complex.I * x) / 2, (-y - Complex.I * z) / 2),
      ((y - Complex.I * z) / 2, (w + Complex.I * x) / 2)), ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hq / 4 - (x ^ 2 + z ^ 2) / 4 * hI
    · simp only [clemens, Prod.mk.injEq]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      refine ⟨⟨by ring, ?_⟩, ⟨by ring, ?_⟩⟩
      · linear_combination -x * hI
      · linear_combination -z * hI
