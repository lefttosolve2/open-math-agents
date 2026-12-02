import OMAStatements.S_mo_262980

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  set y₁ : ℝ := if 0 ≤ a * 1 + b then 1 else 0
  set y₂ : ℝ := if 0 ≤ a * (-1) + b then 1 else 0
  refine ⟨(y₁ - y₂) / 2, (y₁ + y₂) / 2, ?_⟩
  rintro x (rfl | rfl)
  · change (y₁ - y₂) / 2 * (-1) + (y₁ + y₂) / 2 = y₂
    ring
  · change (y₁ - y₂) / 2 * 1 + (y₁ + y₂) / 2 = y₁
    ring
