import OMAStatements.S_mo_218827

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  have hp : ∀ steps : List (ℤ × ℤ),
      (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      (steps.map (fun v => v.1+v.2)).sum % 2 = (steps.length : ℤ) % 2 := by
    intro steps
    induction steps with
    | nil => simp
    | cons v vs ih =>
      intro h
      have hv := h v (by simp)
      have ht : ∀ x ∈ vs, x = (1,0) ∨ x = (-1,0) ∨ x = (0,1) ∨ x = (0,-1) :=
        fun x hx => h x (by simp [hx])
      have htail := ih ht
      rcases hv with hv | hv | hv | hv <;> subst v <;> simp at * <;> omega
  intro steps h hzero
  have hh := hp steps h
  rw [hzero] at hh
  omega