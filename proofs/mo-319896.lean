import OMAStatements.S_mo_319896

open OMA.S_mo_319896

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hsd n
  refine ⟨?_, ?_⟩
  · intro i h x
    have a1 : ¬ i = i + 1 + 1 := by omega
    have a2 : ¬ i + 1 + 1 = i := by omega
    have a3 : ¬ i = i + 1 := by omega
    have a4 : ¬ i + 1 = i := by omega
    funext j
    simp only [s]
    by_cases h0 : j.val = i
    · simp [h0, a1, a2, a3, a4]
      exact (hsd _ _ _).symm
    · by_cases h1 : j.val = i + 1
      · simp [h0, h1, a1, a2, a3, a4]
      · by_cases h2 : j.val = i + 2
        · simp [h0, h1, h2, a1, a2, a3, a4]
        · simp [h0, h1, h2, a1, a2, a3, a4]
  · intro i j hi hj x hij
    have b1 : ¬ i = j := by omega
    have b2 : ¬ i = j + 1 := by omega
    have b3 : ¬ i + 1 = j := by omega
    have b4 : ¬ j = i := by omega
    have b5 : ¬ j = i + 1 := by omega
    have b6 : ¬ j + 1 = i := by omega
    have b7 : ¬ j + 1 = i + 1 := by omega
    have b8 : ¬ i + 1 = j + 1 := by omega
    funext t
    simp only [s]
    by_cases h0 : t.val = i
    · simp [h0, b1, b2, b3, b4, b5, b6, b7, b8]
    · by_cases h1 : t.val = i + 1
      · simp [h1, b1, b2, b3, b4, b5, b6, b7, b8]
      · by_cases h2 : t.val = j
        · simp [h2, b1, b2, b3, b4, b5, b6, b7, b8]
        · by_cases h3 : t.val = j + 1
          · simp [h3, b1, b2, b3, b4, b5, b6, b7, b8]
          · simp [h0, h1, h2, h3]
