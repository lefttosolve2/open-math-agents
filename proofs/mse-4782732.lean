import OMAStatements.S_mse_4782732

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n hlo hhi hn
  let p : ℕ → ℕ := fun i => ([2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 5,
    2, 7, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 5, 2, 7, 2, 3,
    2, 5, 2, 7, 2, 3, 2, 3, 2, 5, 2, 7, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 7, 2, 3, 2, 5, 2, 3, 2, 5, 2, 7, 2, 3, 2, 5, 2, 7] : List ℕ).getD i 2
  have checked : ∀ i : ℕ, 7 ≤ i → i ≤ 99 → i % 2 = 1 →
      (p i).Prime ∧ (i - 3 - p i).Prime ∧ i = 3 + p i + (i - 3 - p i) := by
    intro i hi1 hi2 hi3
    interval_cases i <;> first
      | omega
      | dsimp only [p]; decide
  exact ⟨p n, n - 3 - p n, checked n hlo hhi hn⟩
