import OMAStatements.S_mo_218827

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hsteps hsum
  have hpar : ∀ l : List (ℤ × ℤ),
      (∀ v ∈ l, v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1)) →
      (l.map (fun v => v.1 + v.2)).sum % 2 = (l.length : ℤ) % 2 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons v vs ih =>
      intro hv
      have hv1 : v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1) := hv v (by simp)
      have hvs := ih (fun w hw => hv w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rcases hv1 with rfl | rfl | rfl | rfl <;> omega
  have h := hpar steps hsteps
  rw [hsum] at h
  omega
