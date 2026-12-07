import OMAStatements.S_mo_403044

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨a, b, c⟩ (hv : a + b + c = 0)
  · refine ⟨(a, b), by simp; linarith, fun ⟨x, y⟩ h => ?_⟩
    simp at h; simp [h]
  intro hne l hl
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hl
  obtain ⟨h1, h2, h3⟩ := hl
  obtain rfl := (mul_eq_zero.1 (by linear_combination hv - h1 - h3 - l * h1 : a * (1 + l + l ^ 2) = 0)).resolve_right
    (by nlinarith [sq_nonneg (2 * l + 1)])
  exact hne (by simp [h1, h3])
