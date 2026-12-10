import OMAStatements.S_mse_4782732

/-! A finite prime search for the odd integers from 7 to 99. -/

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  have table : ∀ m : Fin 100, 7 ≤ m.val → m.val % 2 = 1 →
      ∃ p : Fin 20, p.val.Prime ∧ (m.val - 3 - p.val).Prime ∧ 3 + p.val ≤ m.val := by
    decide +kernel
  intro n hlo hhi hn
  obtain ⟨p, hp, hq, hle⟩ := table ⟨n, by omega⟩ hlo hn
  change 3 + p.val ≤ n at hle
  exact ⟨p.val, n - 3 - p.val, hp, hq, by omega⟩
