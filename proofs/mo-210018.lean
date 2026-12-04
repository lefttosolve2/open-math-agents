import OMAStatements.S_mo_210018

theorem OMA.solution : type_of% @OMA.S_mo_210018.main := by
  intro k p hp i
  classical
  have h1 : (∑ x : Fin k, ∑ y : Fin k, p x * p y * (if x = i then (1 : ℝ) else 0)) = p i := by
    simp [← Finset.mul_sum, hp]
  have h2 : (∑ x : Fin k, ∑ y : Fin k, p x * p y * (if y = i then (1 : ℝ) else 0)) = p i := by
    simp [← Finset.sum_mul, hp]
  simp only [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [h1, h2]
  ring