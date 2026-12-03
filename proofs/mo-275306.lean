import OMAStatements.S_mo_275306

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N ha0 ha1 hN
  have h1 : (∫ x in (0 : ℝ)..N, x ^ (-alpha)) = N ^ (1 - alpha) / (1 - alpha) := by
    rw [integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith)]
    have : -alpha + 1 = 1 - alpha := by ring
    rw [this, sub_zero]
  have h2 : (∫ x in (0 : ℝ)..N, x ^ (1 - alpha)) = N ^ (2 - alpha) / (2 - alpha) := by
    rw [integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith)]
    have : 1 - alpha + 1 = 2 - alpha := by ring
    rw [this, sub_zero]
  rw [h1, h2]
  have hpow : N * N ^ (1 - alpha) = N ^ (2 - alpha) := by
    calc
      N * N ^ (1 - alpha) = N ^ (1 : ℝ) * N ^ (1 - alpha) := by rw [Real.rpow_one]
      _ = N ^ (1 + (1 - alpha)) := (Real.rpow_add hN 1 (1 - alpha)).symm
      _ = N ^ (2 - alpha) := by congr 1; ring
  have ha1' : 1 - alpha ≠ 0 := by linarith
  have ha2' : 2 - alpha ≠ 0 := by linarith
  calc
    N * (N ^ (1 - alpha) / (1 - alpha)) - N ^ (2 - alpha) / (2 - alpha)
        = (N * N ^ (1 - alpha)) / (1 - alpha) - N ^ (2 - alpha) / (2 - alpha) := by ring
    _ = N ^ (2 - alpha) / (1 - alpha) - N ^ (2 - alpha) / (2 - alpha) := by rw [hpow]
    _ = N ^ (2 - alpha) / ((1 - alpha) * (2 - alpha)) := by field_simp [ha1', ha2']; ring
