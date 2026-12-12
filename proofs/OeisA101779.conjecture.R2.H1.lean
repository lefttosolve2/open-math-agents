import OMAReductions.R_OeisA101779_conjecture_R2

-- Step OeisA101779.conjecture.R2.H1: hypothesis H1 of reduction OeisA101779.conjecture.R2
-- Credit: @lennyRug
-- H1 := ∀ n : ℕ, 6 ≤ n → n ≤ 8 → ∃ k : ℕ, Ak n k

theorem OMA.solution : OMA.R_OeisA101779_conjecture_R2.H1 := by
  intro n _ h8
  refine ⟨2894219, fun i h1 hi => ?_⟩
  have h : i ≤ 8 := le_trans hi h8
  interval_cases i <;> norm_num

