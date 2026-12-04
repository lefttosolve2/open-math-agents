import OMAStatements.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  let e : ℝ := min 1 (B / (2 * (C * A + 1)))
  have hden : 0 < 2 * (C * A + 1) := by positivity
  have he_pos : 0 < e := lt_min zero_lt_one (div_pos hB hden)
  have he_le1 : e ≤ 1 := min_le_left _ _
  have he_le2 : e ≤ B / (2 * (C * A + 1)) := min_le_right _ _
  refine ⟨e, he_pos, ?_⟩
  have hsq : e ^ 2 ≤ e := by nlinarith
  have hCA_nonneg : 0 ≤ C * A := mul_nonneg hC hA.le
  have hlt : C * A * e ^ 2 < B := by
    calc
      C * A * e ^ 2 ≤ C * A * e := by nlinarith
      _ ≤ C * A * (B / (2 * (C * A + 1))) := by nlinarith
      _ < B := by
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith
  have he2_pos : 0 < e ^ 2 := sq_pos_of_pos he_pos
  calc
    C * A * e ^ 4 = (C * A * e ^ 2) * e ^ 2 := by ring
    _ < B * e ^ 2 := mul_lt_mul_of_pos_right hlt he2_pos
