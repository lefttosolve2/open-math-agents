import OMAStatements.S_oeis_a089637

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a089637.main := by
  intro h
  choose p hp using h
  have hmem : ∀ n, OMA.S_oeis_a089637.TwinStart (p n) := by
    intro n
    obtain ⟨q, hcon, _⟩ := (hp n).1
    exact hcon.1
  have hinj : Function.Injective p := by
    intro n1 n2 heq
    obtain ⟨q1, hcon1, hc1⟩ := (hp n1).1
    obtain ⟨q2, hcon2, hc2⟩ := (hp n2).1
    rw [heq] at hcon1 hc1
    have hq : q1 = q2 := by
      rcases lt_trichotomy q1 q2 with hlt | rfl | hgt
      · exfalso; exact hcon2.2.2.2 ⟨q1, hcon1.2.1, hcon1.2.2.1, hlt⟩
      · rfl
      · exfalso; exact hcon1.2.2.2 ⟨q2, hcon2.2.1, hcon2.2.2.1, hgt⟩
    exact hc1.symm.trans (hq ▸ hc2)
  exact Set.infinite_of_injective_forall_mem hinj hmem
