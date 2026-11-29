import OMAStatements.S_mo_68351

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68351.main) := by
  intro h
  let m := 14478292443584
  obtain ⟨i, hi, hn⟩ := h 43 (by decide) m (by decide)
  have cover : ∀ j : Fin 86, ∃ p : Fin 42, p.val + 2 ∣ m + j.val := by decide
  obtain ⟨p, hp⟩ := cover ⟨i, hi⟩
  have hmin := Nat.minFac_le_of_dvd (n := m + i) (Nat.le_add_left 2 p.val) hp
  have := p.isLt
  omega
