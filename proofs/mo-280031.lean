import OMAStatements.S_mo_280031

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hsum_nn : 0 ≤ ∑ j : Fin n, |a j| :=
    Finset.sum_nonneg fun j _ => abs_nonneg (a j)
  by_cases ha0 : a i0 = 0
  · refine ⟨Pi.single i0 1, ⟨i0, by simp⟩, ?_, ?_⟩
    · rw [Finset.sum_eq_single i0]
      · simp [ha0]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i0) h
    · intro i
      by_cases hi : i = i0
      · subst hi
        simp only [Pi.single_eq_same, abs_one]
        linarith
      · simp only [Pi.single_eq_of_ne hi, abs_zero]
        linarith
  · let x : Fin n → ℤ := fun i => if i = i0 then -a i1 else if i = i1 then a i0 else 0
    refine ⟨x, ⟨i1, ?_⟩, ?_, ?_⟩
    · simp [x, h01.symm, ha0]
    · have hpair : ∑ i : Fin n, a i * x i = a i0 * x i0 + a i1 * x i1 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))]
        · rw [Finset.sum_pair h01]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [x, hj.1, hj.2]
      rw [hpair]
      simp only [x, ite_true, h01.symm, ite_false]
      ring
    · intro i
      have hle_sum : ∀ k : Fin n, |a k| ≤ ∑ j : Fin n, |a j| := fun k =>
        Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ k)
      by_cases hi0 : i = i0
      · subst hi0
        simp only [x, ite_true, abs_neg]
        linarith [hle_sum i1]
      · by_cases hi1 : i = i1
        · subst hi1
          simp only [x, hi0, ite_false, ite_true]
          linarith [hle_sum i0]
        · simp only [x, hi0, hi1, ite_false, abs_zero]
          linarith
