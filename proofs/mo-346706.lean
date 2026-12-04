import OMAStatements.S_mo_346706

theorem OMA.solution : type_of% @OMA.S_mo_346706.main := by
  intro v e f c d p q r hv hEuler hDegree hFace hCell
  apply mul_right_cancel₀ (ne_of_gt hv)
  calc
    2 * p * r * v = 2 * e * (p * r - q * r + 2 * q) := by
      linear_combination (2 * p * r) * hEuler +
        (4 - 2 * r) * hFace + (2 * p) * hCell
    _ = d * (p * r - q * r + 2 * q) * v := by
      rw [← hDegree]
      ring
