import OMAStatements.S_mo_356892

open Filter OMA.S_mo_356892 in
theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hf : ∀ b, 0 < factor b ∧ factor b ≤ 1 / 2 := by
    intro b; cases b <;> norm_num [factor]
  have key : ∀ n, 0 ≤ run choose r n ∧ run choose r n ≤ (1 / 2 : ℝ) ^ n * r := by
    intro n
    induction n with
    | zero => simp [run, hr.1]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hf (choose n)
      simp only [run]
      refine ⟨mul_nonneg h1.le ih.1, ?_⟩
      calc factor (choose n) * run choose r n ≤ 1 / 2 * ((1 / 2 : ℝ) ^ n * r) :=
            mul_le_mul h2 ih.2 ih.1 (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * r := by ring
  refine ⟨fun n => ⟨(key n).1, (key n).2.trans ?_⟩, ?_, ?_⟩
  · calc (1 / 2 : ℝ) ^ n * r ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) hr.2 hr.1 zero_le_one
      _ = 1 := by norm_num
  · have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * r) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => (key n).1) (fun n => (key n).2)
  · intro hr0 n
    induction n with
    | zero => simpa [run] using hr0
    | succ n ih => simp only [run]; exact mul_pos (hf _).1 ih
