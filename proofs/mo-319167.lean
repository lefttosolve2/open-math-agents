import OMAStatements.S_mo_319167

open OMA.S_mo_319167

lemma A1_neg (x : ℝ) (hx : x < 0) : x ∈ A 1 := by
  show x ∈ S (A 0)
  refine ⟨1, fun _ => 1, fun _ => (1/2 : ℝ), le_refl _, ?_, ?_, ?_, ?_⟩
  · intro i j _; exact Subsingleton.elim i j
  · intro i; exact ⟨(1/2 : ℚ), by push_cast; ring⟩
  · intro i; exact ⟨⟨1, by simp⟩, one_ne_zero⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [Real.rpow_def_of_neg hx]
    have : (1/2 : ℝ) * Real.pi = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two, mul_zero]

lemma A1_one : (1 : ℝ) ∈ A 1 := by
  show (1:ℝ) ∈ S (A 0)
  refine ⟨2, ![1, -1], ![1, 0], by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · intro i; fin_cases i
    · exact ⟨⟨1, by simp⟩, by simp⟩
    · exact ⟨⟨-1, by simp⟩, by simp⟩
  · simp [Fin.sum_univ_two]

lemma A1_zero : (0 : ℝ) ∈ A 1 := by
  show (0:ℝ) ∈ S (A 0)
  refine ⟨1, fun _ => 1, fun _ => 1, le_refl _, ?_, ?_, ?_, ?_⟩
  · intro i j _; exact Subsingleton.elim i j
  · intro i; exact ⟨1, by simp⟩
  · intro i; exact ⟨⟨1, by simp⟩, one_ne_zero⟩
  · simp

lemma A2_all (x : ℝ) : x ∈ A 2 := by
  show x ∈ S (A 1)
  rcases le_or_gt x 0 with hx | hx
  · refine ⟨1, fun _ => -1, fun _ => (-1/2 : ℝ), le_refl _, ?_, ?_, ?_, ?_⟩
    · intro i j _; exact Subsingleton.elim i j
    · intro i; exact A1_neg _ (by norm_num)
    · intro i; exact ⟨A1_neg _ (by norm_num), by norm_num⟩
    · simp only [Finset.univ_unique, Finset.sum_singleton]
      rcases hx.lt_or_eq with hx | hx
      · rw [Real.rpow_def_of_neg hx]
        have : (-1/2 : ℝ) * Real.pi = -(Real.pi / 2) := by ring
        rw [this, Real.cos_neg, Real.cos_pi_div_two]; ring
      · subst hx; rw [Real.zero_rpow (by norm_num)]; ring
  · refine ⟨2, ![1, -x], ![1, 0], by norm_num, ?_, ?_, ?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i
      · exact A1_one
      · exact A1_zero
    · intro i; fin_cases i
      · exact ⟨A1_one, by simp⟩
      · exact ⟨A1_neg _ (by simpa using hx), by simp; exact hx.ne'⟩
    · simp [Fin.sum_univ_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319167.main) := by
  intro h
  have h2 := h 2
  exact h2.2 (fun x _ => A2_all x)
