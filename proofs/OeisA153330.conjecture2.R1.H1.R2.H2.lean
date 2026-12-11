import OMAReductions.R_OeisA153330_conjecture2_R1_H1_R2

-- Step OeisA153330.conjecture2.R1.H1.R2.H2: hypothesis H2 of reduction OeisA153330.conjecture2.R1.H1.R2
-- Credit: Claude (claude-opus-5-5)
-- H2 := OeisA153330.a 1 = some 1 ∧ OeisA153330.a 2 = some 6

open OeisA153330 in
theorem OMA.solution : OMA.R_OeisA153330_conjecture2_R1_H1_R2.H2 := by
  have h1 : IsLeast {k : ℕ | (collatzStep^[k]) 1 = 1} 0 := ⟨rfl, by simp [lowerBounds]⟩
  have h2 : IsLeast {k : ℕ | (collatzStep^[k]) 2 = 1} 1 := by
    constructor
    · rfl
    · intro k hk; by_contra! h; interval_cases k; revert hk; decide
  have h3 : IsLeast {k : ℕ | (collatzStep^[k]) 3 = 1} 7 := by
    constructor
    · rfl
    · intro k hk; by_contra! h; interval_cases k <;> revert hk <;> decide
  have hs1 : collatzSteps 1 = some 0 := by
    have h : ∃ k, (collatzStep^[k]) 1 = 1 := ⟨0, h1.1⟩
    rw [collatzSteps, if_neg (by omega), if_pos h, h1.csInf_eq]
  have hs2 : collatzSteps 2 = some 1 := by
    have h : ∃ k, (collatzStep^[k]) 2 = 1 := ⟨1, h2.1⟩
    rw [collatzSteps, if_neg (by omega), if_pos h, h2.csInf_eq]
  have hs3 : collatzSteps 3 = some 7 := by
    have h : ∃ k, (collatzStep^[k]) 3 = 1 := ⟨7, h3.1⟩
    rw [collatzSteps, if_neg (by omega), if_pos h, h3.csInf_eq]
  constructor
  · rw [a, if_neg (by omega), hs2, hs1]; rfl
  · rw [a, if_neg (by omega), hs3, hs2]; rfl
