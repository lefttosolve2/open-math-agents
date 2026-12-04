import OMAStatements.S_mo_280601

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s _ hs_sq
  have hcoord_sq : (1 / s) ^ 2 = (1 : ℝ) / 3 := by
    rw [div_pow, one_pow, hs_sq]
  have hcoord : s⁻¹ * s⁻¹ = (3 : ℝ)⁻¹ := by
    simpa only [one_div, pow_two] using hcoord_sq
  constructor
  · rintro ⟨a, b⟩
    cases a <;> cases b <;>
      norm_num [OMA.S_mo_280601.p, Fin.sum_univ_three, Matrix.cons_val_two, neg_div, hcoord]
  · rintro ⟨a, b⟩ ⟨c, d⟩ hne
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp at hne <;>
      norm_num [OMA.S_mo_280601.p, Fin.sum_univ_three, Matrix.cons_val_two, neg_div, hcoord]
