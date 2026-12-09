import OMAStatements.S_mse_4157573
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have h1 : p ≡ 1 [ZMOD 4] := by simpa [Int.ModEq] using hp
  have h2 : p ^ k ≡ 1 [ZMOD 4] := by simpa using h1.pow k
  have h3 : (4 : ℤ) ∣ p ^ k - 1 := h2.symm.dvd
  have h4 : (4 : ℤ) ∣ m ^ 2 - 1 := by
    obtain ⟨a, ha⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    exact ⟨a ^ 2 + a, by subst ha; ring⟩
  have h5 : (4 : ℤ) ∣ m ^ 2 - p ^ k := by
    have := dvd_sub h4 h3
    have e : m ^ 2 - 1 - (p ^ k - 1) = m ^ 2 - p ^ k := by ring
    rwa [e] at this
  refine ⟨Int.emod_eq_zero_of_dvd h5, ?_⟩
  intro h
  rw [h] at h5
  omega