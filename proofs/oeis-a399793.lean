import OMAStatements.S_oeis_a399793

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a399793.main) := by
  intro h
  have h13 := h 13 (by omega)
  have h7 : 7 ∈ {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 13 ∧ OMA.S_oeis_a399793.Bad s ∧ s.card = k} := by
    refine ⟨{1, 2, 9, 10, 11, 12, 13}, by decide, ?_, by decide⟩
    rintro ⟨f, hf, hsum⟩
    have hf1 : f 1 = -1 ∨ f 1 = 1 := hf 1 (by decide)
    have hf2 : f 2 = -1 ∨ f 2 = 1 := hf 2 (by decide)
    have hf9 : f 9 = -1 ∨ f 9 = 1 := hf 9 (by decide)
    have hf10 : f 10 = -1 ∨ f 10 = 1 := hf 10 (by decide)
    have hf11 : f 11 = -1 ∨ f 11 = 1 := hf 11 (by decide)
    have hf12 : f 12 = -1 ∨ f 12 = 1 := hf 12 (by decide)
    have hf13 : f 13 = -1 ∨ f 13 = 1 := hf 13 (by decide)
    simp [Finset.sum_insert, Finset.sum_singleton, abs_le] at hsum
    have hpar : (f 9 + f 10 + f 11 + f 12 + f 13) % 2 = 1 := by omega
    omega
  have hle : 7 ≤ (if 13 % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then 13 / 2 else 13 / 2 - 1) := h13.2 h7
  have hval : (if 13 % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then 13 / 2 else 13 / 2 - 1) = 6 := by decide
  omega
