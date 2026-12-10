import OMAStatements.S_mo_120545

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x ha hc
  have hden : (a + b * x) * (c + d * x) ≠ 0 := mul_ne_zero ha hc
  constructor
  · intro h
    rw [div_add_div _ _ ha hc] at h
    have h' : u * (c + d * x) + v * (a + b * x) = 0 := by
      have h2 : u * (c + d * x) + (a + b * x) * v = 0 := by
        rw [div_eq_zero_iff] at h
        rcases h with h1 | h1
        · exact h1
        · exact absurd h1 hden
      rw [show u * (c + d * x) + v * (a + b * x) = u * (c + d * x) + (a + b * x) * v from by ring]
      exact h2
    exact h'
  · intro h
    rw [div_add_div _ _ ha hc]
    rw [show u * (c + d * x) + (a + b * x) * v = u * (c + d * x) + v * (a + b * x) from by ring]
    rw [h, zero_div]
