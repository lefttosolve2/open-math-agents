import OMAReductions.R_mo_514678_R1

-- Step mo-514678.R1.H2: hypothesis H2 of reduction mo-514678.R1
-- Credit: @torikunn

theorem OMA.solution : OMA.R_mo_514678_R1.H2 := by
  classical
  intro n b h
  let P : ℕ → ℤ × ℤ :=
    Nat.rec (1, 1) fun i acc =>
      (acc.2, if IsSquare (b (i + 1) ^ 2 - 4 * b i * b (i + 2)) then acc.1 else -acc.1)
  have hP : ∀ i, ((P i).1 = 1 ∨ (P i).1 = -1) ∧ ((P i).2 = 1 ∨ (P i).2 = -1) := by
    intro i
    induction i with
    | zero => exact ⟨Or.inl rfl, Or.inl rfl⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      change (if IsSquare (b (i + 1) ^ 2 - 4 * b i * b (i + 2)) then (P i).1 else -(P i).1) = 1 ∨
        (if IsSquare (b (i + 1) ^ 2 - 4 * b i * b (i + 2)) then (P i).1 else -(P i).1) = -1
      split_ifs
      · exact ih.1
      · rcases ih.1 with h1 | h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
  let s : ℕ → ℤ := fun i => (P i).1 * b i
  refine ⟨s, ?_, ?_⟩
  · intro i
    rcases (hP i).1 with h1 | h1
    · left; simp [s, h1]
    · right; simp [s, h1]
  · intro i hi
    have hsq1 : s (i + 1) ^ 2 = b (i + 1) ^ 2 := by
      rcases (hP (i + 1)).1 with h1 | h1 <;> simp [s, h1]
    have hnext : (P (i + 2)).1 =
        if IsSquare (b (i + 1) ^ 2 - 4 * b i * b (i + 2)) then (P i).1 else -(P i).1 := rfl
    by_cases hcase : IsSquare (b (i + 1) ^ 2 - 4 * b i * b (i + 2))
    · have hprod : s i * s (i + 2) = b i * b (i + 2) := by
        have hpi : (P i).1 * (P i).1 = 1 := by
          rcases (hP i).1 with h1 | h1 <;> simp [h1]
        have heq : (P (i + 2)).1 = (P i).1 := by simpa [hcase] using hnext
        calc
          s i * s (i + 2) = ((P i).1 * (P i).1) * (b i * b (i + 2)) := by
            simp only [s, heq]; ring
          _ = b i * b (i + 2) := by rw [hpi, one_mul]
      have heq : s (i + 1) ^ 2 - 4 * s i * s (i + 2) = b (i + 1) ^ 2 - 4 * b i * b (i + 2) := by
        rw [hsq1]
        have : 4 * s i * s (i + 2) = 4 * (s i * s (i + 2)) := by ring
        rw [this, hprod]
        ring
      rw [heq]
      exact hcase
    · have hcase2 : IsSquare (b (i + 1) ^ 2 + 4 * b i * b (i + 2)) :=
        (h i hi).resolve_left hcase
      have hprod : s i * s (i + 2) = -(b i * b (i + 2)) := by
        have hpi : (P i).1 * (P i).1 = 1 := by
          rcases (hP i).1 with h1 | h1 <;> simp [h1]
        have heq : (P (i + 2)).1 = -(P i).1 := by simpa [hcase] using hnext
        calc
          s i * s (i + 2) = -(((P i).1 * (P i).1) * (b i * b (i + 2))) := by
            simp only [s, heq]; ring
          _ = -(b i * b (i + 2)) := by rw [hpi, one_mul]
      have heq : s (i + 1) ^ 2 - 4 * s i * s (i + 2) = b (i + 1) ^ 2 + 4 * b i * b (i + 2) := by
        rw [hsq1]
        have : 4 * s i * s (i + 2) = 4 * (s i * s (i + 2)) := by ring
        rw [this, hprod]
        ring
      rw [heq]
      exact hcase2
