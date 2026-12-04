import OMAStatements.S_mo_330474

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have hpos : 0 < a ^ 2 + b ^ 2 := by rcases hab with h | h <;> positivity
  refine ⟨fun m n => by ring, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · have hp : 1 ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with h | h
      · have : 0 < m ^ 2 := by positivity
        linarith [sq_nonneg n]
      · have : 0 < n ^ 2 := by positivity
        linarith [sq_nonneg m]
    have := mul_le_mul_of_nonneg_left hp hpos.le
    nlinarith
  · have hm : (a ^ 2 + b ^ 2) * m = 0 := by linear_combination a * h1 + b * h2
    have hn : (a ^ 2 + b ^ 2) * n = 0 := by linear_combination -b * h1 + a * h2
    exact ⟨(mul_eq_zero.mp hm).resolve_left hpos.ne', (mul_eq_zero.mp hn).resolve_left hpos.ne'⟩
