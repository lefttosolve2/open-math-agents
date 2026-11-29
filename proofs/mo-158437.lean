import OMAStatements.S_mo_158437

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  let S := I - G * A⁻¹ * C
  let R := H - G * A⁻¹ * B
  let Y := S⁻¹ * R
  let X := A⁻¹ * (B - C * Y)
  let L := fromBlocks A C G I
  letI := A.invertibleOfIsUnitDet hA
  have hL : IsUnit L.det := by
    change IsUnit (fromBlocks A C G I).det
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    exact hA.mul hS
  have hy : S * Y = R := mul_nonsing_inv_cancel_left _ _ hS
  have hx : A * X + C * Y = B := by
    change A * (A⁻¹ * (B - C * Y)) + C * Y = B
    rw [mul_nonsing_inv_cancel_left _ _ hA, sub_add_cancel]
  have hz : G * X + I * Y = H := by
    change (I - G * A⁻¹ * C) * Y = H - G * A⁻¹ * B at hy
    change G * (A⁻¹ * (B - C * Y)) + I * Y = H
    rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, sub_add_eq_add_sub,
      add_comm (G * A⁻¹ * B), ← sub_add_eq_add_sub, ← Matrix.sub_mul, hy, sub_add_cancel]
  have hsolve : L⁻¹ * fromRows B H = fromRows X Y := by
    have he : L * fromRows X Y = fromRows B H := by
      change fromBlocks A C G I * fromRows X Y = _
      rw [fromBlocks_mul_fromRows, hx, hz]
    rw [← he, ← Matrix.mul_assoc, nonsing_inv_mul L hL, Matrix.one_mul]
  refine ⟨hL, ?_⟩
  change (E - D * A⁻¹ * B) - (F - D * A⁻¹ * C) * S⁻¹ * R =
    E - fromCols D F * L⁻¹ * fromRows B H
  rw [Matrix.mul_assoc (fromCols D F), hsolve, fromCols_mul_fromRows, Matrix.mul_assoc (F - D * A⁻¹ * C)]
  change E - D * A⁻¹ * B - (F - D * A⁻¹ * C) * Y =
    E - (D * (A⁻¹ * (B - C * Y)) + F * Y)
  simp only [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  abel
