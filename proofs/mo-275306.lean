import OMAStatements.S_mo_275306

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N _ ha1 hN
  have integral_from_zero (r : ℝ) (hr : -1 < r) :
      (∫ x in (0 : ℝ)..N, x ^ r) = N ^ (r + 1) / (r + 1) := by
    have hexponent : 0 < r + 1 := by linarith
    rw [integral_rpow (Or.inl hr), Real.zero_rpow hexponent.ne', sub_zero]
  have hpower : N * N ^ (1 - alpha) = N ^ (2 - alpha) := by
    calc
      N * N ^ (1 - alpha) = N ^ ((1 : ℝ) + (1 - alpha)) := by
        rw [Real.rpow_add hN, Real.rpow_one]
      _ = N ^ (2 - alpha) := by
        rw [show (1 : ℝ) + (1 - alpha) = 2 - alpha by ring]
  rw [integral_from_zero (-alpha) (by linarith),
    integral_from_zero (1 - alpha) (by linarith),
    show -alpha + 1 = 1 - alpha by ring,
    show 1 - alpha + 1 = 2 - alpha by ring,
    ← mul_div_assoc, hpower]
  have h₁ : 1 - alpha ≠ 0 := (sub_pos.mpr ha1).ne'
  have h₂ : 2 - alpha ≠ 0 := ne_of_gt (by linarith)
  field_simp [h₁, h₂]
  ring
