import OMAStatements.S_mse_2076778

-- Problem: Sequential square plane-tiling patches
-- Upstream: formal-conjectures statements/mse-2076778.lean:0 (declaration OMA.S_mse_2076778.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  have h5 : (x + 3 * y) % 5 = 0 ∨ (x + 3 * y) % 5 = 1 ∨ (x + 3 * y) % 5 = 2 ∨
      (x + 3 * y) % 5 = 3 ∨ (x + 3 * y) % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h
  · refine ⟨(0, (2 * (x - 0) + (y - 0)) / 5, (2 * (y - 0) - (x - 0)) / 5), ?_, ?_⟩
    · simp only [place, cell, Prod.ext_iff]
      simp
      omega
    · rintro ⟨r, i, j⟩ hz
      fin_cases r <;> simp [place, cell, Prod.ext_iff] at hz ⊢ <;> omega
  · refine ⟨(1, (2 * (x - 1) + (y - 0)) / 5, (2 * (y - 0) - (x - 1)) / 5), ?_, ?_⟩
    · simp only [place, cell, Prod.ext_iff]
      simp
      omega
    · rintro ⟨r, i, j⟩ hz
      fin_cases r <;> simp [place, cell, Prod.ext_iff] at hz ⊢ <;> omega
  · refine ⟨(2, (2 * (x - 2) + (y - 0)) / 5, (2 * (y - 0) - (x - 2)) / 5), ?_, ?_⟩
    · simp only [place, cell, Prod.ext_iff]
      simp
      omega
    · rintro ⟨r, i, j⟩ hz
      fin_cases r <;> simp [place, cell, Prod.ext_iff] at hz ⊢ <;> omega
  · refine ⟨(3, (2 * (x - 0) + (y - 1)) / 5, (2 * (y - 1) - (x - 0)) / 5), ?_, ?_⟩
    · simp only [place, cell, Prod.ext_iff]
      simp
      omega
    · rintro ⟨r, i, j⟩ hz
      fin_cases r <;> simp [place, cell, Prod.ext_iff] at hz ⊢ <;> omega
  · refine ⟨(4, (2 * (x - 1) + (y - 1)) / 5, (2 * (y - 1) - (x - 1)) / 5), ?_, ?_⟩
    · simp only [place, cell, Prod.ext_iff]
      simp
      omega
    · rintro ⟨r, i, j⟩ hz
      fin_cases r <;> simp [place, cell, Prod.ext_iff] at hz ⊢ <;> omega
