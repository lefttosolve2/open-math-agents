import OMAStatements.S_mo_373923

/-- In the regular local ring `ℚ`, the unit ideal has infinite height and every prime ideal
has height zero, so the unit ideal cannot contain a prime ideal of height one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373923.main) := by
  intro claim
  have hunit : (1 : ℕ∞) < (⊤ : Ideal ℚ).height := by simp [Ideal.height_top]
  obtain ⟨P, hP, hheight, _⟩ := claim ℚ ⊤ 1 hunit
  rw [@Ideal.eq_bot_of_prime _ _ P hP, Ideal.height_bot] at hheight
  exact zero_ne_one hheight
