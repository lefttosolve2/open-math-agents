import OMAStatements.S_mo_280031

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hle : ∀ j, |a j| ≤ ∑ j : Fin (m + 2), |a j| := fun j =>
    Finset.single_le_sum (f := fun j => |a j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hpos : 0 ≤ ∑ j : Fin (m + 2), |a j| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  by_cases h : a 0 = 0 ∧ a 1 = 0
  · refine ⟨fun i => if i = 0 then 1 else 0, ⟨0, by simp⟩, ?_, ?_⟩
    · simp [h.1]
    · intro i
      by_cases hi : i = 0 <;> simp [hi] <;> linarith
  · refine ⟨fun i => a 1 * (if i = 0 then 1 else 0) - a 0 * (if i = 1 then 1 else 0), ?_, ?_, ?_⟩
    · by_cases h0 : a 0 = 0
      · refine ⟨0, ?_⟩
        have h1 : a 1 ≠ 0 := fun h1 => h ⟨h0, h1⟩
        simpa using h1
      · refine ⟨1, ?_⟩
        simpa using h0
    · simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    · intro i
      have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp [Fin.ext_iff]
      by_cases hi0 : i = 0
      · subst hi0
        simp [h01]
        linarith [hle 1]
      · by_cases hi1 : i = 1
        · subst hi1
          simp [h01.symm]
          linarith [hle 0]
        · simp [hi0, hi1]
          linarith
