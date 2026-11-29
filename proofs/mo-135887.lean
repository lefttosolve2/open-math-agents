import OMAStatements.S_mo_135887

theorem OMA.solution : type_of% @OMA.S_mo_135887.main := by
  refine ⟨1 / 3, 1 / 4, by norm_num, ?_⟩
  intro p k
  have hn : (2 : ℤ) ^ k - 3 * p ≠ 0 := by
    intro h
    have e : (2 : ℤ) ^ k = 3 * p := sub_eq_zero.mp h
    have ez := congrArg (fun z : ℤ => (z : ZMod 3)) e
    push_cast at ez
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at ez
    have hc : (2 : ZMod 3) ^ k = 1 ∨ (2 : ZMod 3) ^ k = 2 := by
      clear h e ez
      induction k with
      | zero => exact Or.inl (pow_zero _)
      | succ k ih =>
        rw [pow_succ]
        rcases ih with h | h
        · right
          rw [h, one_mul]
        · left
          rw [h]
          decide
    rw [ez] at hc
    rcases hc with h | h
    · exact (by decide : (0 : ZMod 3) ≠ 1) h
    · exact (by decide : (0 : ZMod 3) ≠ 2) h
  have hInt : (1 : ℤ) ≤ |(2 : ℤ) ^ k - 3 * p| := by
    rcases le_total 0 ((2 : ℤ) ^ k - 3 * p) with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega
  have hReal : (1 : ℝ) ≤ |(2 : ℝ) ^ k - 3 * (p : ℝ)| := by exact_mod_cast hInt
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  calc
    (1 / 4 : ℝ) / 2 ^ k < (|(2 : ℝ) ^ k - 3 * (p : ℝ)| / 3) / 2 ^ k :=
      (div_lt_div_iff_of_pos_right hp).2 (by linarith)
    _ = |(((2 : ℝ) ^ k - 3 * (p : ℝ)) / 3) / 2 ^ k| := by
      simp [abs_div, abs_of_pos hp]
    _ = |(1 / 3 : ℝ) - p / 2 ^ k| := by
      congr 1
      field_simp