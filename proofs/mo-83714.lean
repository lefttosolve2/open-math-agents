import OMAStatements.S_mo_83714

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_83714.main := by
  intro m₁ m₂ m₃ h12 h23
  rw [Finset.card_filter, Finset.sum_product]
  have hinner : ∀ a ∈ Finset.range (m₁ + 1),
      ∑ x ∈ Finset.range (m₂ + 1) ×ˢ Finset.range (m₃ + 1),
        (if a ≠ x.1 ∧ a ≠ x.2 ∧ x.1 ≠ x.2 then 1 else 0) = m₂ * (m₃ - 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_product]
    have hstep : ∀ b ∈ Finset.range (m₂ + 1),
        ∑ c ∈ Finset.range (m₃ + 1), (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) =
          if a ≠ b then m₃ - 1 else 0 := by
      intro b hb
      rw [Finset.mem_range] at hb
      by_cases hab : a ≠ b
      · rw [if_pos hab]
        simp only [and_iff_right hab]
        rw [← Finset.card_filter, ← Finset.filter_filter, Finset.filter_ne, Finset.filter_ne]
        have ha3 : a ∈ Finset.range (m₃ + 1) := Finset.mem_range.mpr (by omega)
        have hb3 : b ∈ (Finset.range (m₃ + 1)).erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_range.mpr (by omega)⟩
        rw [Finset.card_erase_of_mem hb3, Finset.card_erase_of_mem ha3, Finset.card_range]
        omega
      · simp [hab]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, Finset.filter_ne, Finset.sum_const,
      smul_eq_mul]
    have ha2 : a ∈ Finset.range (m₂ + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.card_erase_of_mem ha2, Finset.card_range]
    simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]
