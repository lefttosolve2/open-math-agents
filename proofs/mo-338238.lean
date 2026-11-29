import OMAStatements.S_mo_338238

/-!
# mo-338238: the map `f_r` on the punctured disk

Write `A = √(r² - |v|²) > 0` and `B = |v| > 0`, so `f_r(v) = (A / B) · (-y, x)`. Then
`f_r(v) · v = 0` by `ring`, and `|f_r(v)|² = (A/B)² B² = A²`, which gives `|v|² + |f_r(v)|² = r²`.
Applying `f_r` again uses `r² - |f_r(v)|² = B²` and `|f_r(v)| = A`, so the new factor is `B / A`
and `f_r(f_r(v)) = (B/A)(A/B)(-x, -y) = -v`.
-/

-- Problem: MathOverflow 338238 (an area-preserving map of the punctured disk)
-- Credit: @SulkBash

open OMA.S_mo_338238

theorem OMA.solution : type_of% @OMA.S_mo_338238.main := by
  intro r v h0 h1
  obtain ⟨x, y⟩ := v
  simp only [f] at h0 h1 ⊢
  have hA : 0 < r ^ 2 - x ^ 2 - y ^ 2 := by linarith
  set A := Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) with hAdef
  set B := Real.sqrt (x ^ 2 + y ^ 2) with hBdef
  have hApos : 0 < A := Real.sqrt_pos.mpr hA
  have hBpos : 0 < B := Real.sqrt_pos.mpr h0
  have hA2 : A ^ 2 = r ^ 2 - x ^ 2 - y ^ 2 := Real.sq_sqrt hA.le
  have hB2 : B ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt h0.le
  have hw : (A / B * -y) ^ 2 + (A / B * x) ^ 2 = A ^ 2 := by
    calc (A / B * -y) ^ 2 + (A / B * x) ^ 2 = (A / B) ^ 2 * (x ^ 2 + y ^ 2) := by ring
      _ = (A / B) ^ 2 * B ^ 2 := by rw [hB2]
      _ = A ^ 2 := by field_simp
  refine ⟨by ring, by linarith, ?_⟩
  have e1 : r ^ 2 - (A / B * -y) ^ 2 - (A / B * x) ^ 2 = B ^ 2 := by linarith
  rw [e1, hw, Real.sqrt_sq hApos.le, Real.sqrt_sq hBpos.le]
  ext
  · simp only
    field_simp
  · simp only
    field_simp
