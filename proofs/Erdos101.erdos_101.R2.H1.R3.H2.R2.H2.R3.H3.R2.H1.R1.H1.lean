import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1

/-! Compare the barycentric coordinates of the common point on the three cevians. -/

private theorem zero_weights {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x y z : V} (h : ¬ Collinear ℝ ({x, y, z} : Set V)) {a b c : ℝ}
    (hs : a + b + c = 0) (hv : a • x + b • y + c • z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let weights : Fin 3 → ℝ := ![a, b, c]
  have hsum : ∑ i, weights i = 0 := by simpa [weights, Fin.sum_univ_three, add_assoc] using hs
  have ind := affineIndependent_iff_not_collinear_set.mpr h
  have hz := (affineIndependent_iff_of_fintype ℝ ![x, y, z]).mp ind weights hsum
  have he : Finset.univ.weightedVSub ![x, y, z] weights = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination _ hsum]
    simpa [weights, Fin.sum_univ_three, add_assoc] using hv
  exact ⟨hz he 0, hz he 1, hz he 2⟩

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1.H1 := by
  intro x y z w w' w'' noncol ⟨p, hx, hy, hz⟩ a b c hw hw' hw'' ha hc
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  simp only [AffineMap.lineMap_apply_module] at hr hs ht
  rw [hw] at ht
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp only [zero_smul, sub_zero, one_smul, zero_add] at hw''
    exact noncol (by simp [hw'', collinear_pair])
  have hb1 : 1 - b ≠ 0 := by
    intro h
    have : b = 1 := by linarith
    simp only [this, sub_self, zero_smul, one_smul, add_zero] at hw'
    exact noncol (by simp [hw', collinear_pair, Set.insert_comm])
  have ex := zero_weights noncol
    (a := c * t * a - c * (1-r)) (b := c * t * (1-a) + r * (1-c)) (c := c * (1-t) - r)
    (by ring) (by linear_combination (norm := module) c • (ht - hr) - r • hw'')
  have ey := zero_weights noncol
    (a := (1-b) * t * a + s*b) (b := (1-b) * (t*(1-a) - (1-s))) (c := (1-b)*(1-t)-s)
    (by ring) (by linear_combination (norm := module) (1-b) • (ht - hs) - s • hw')
  have hA : t*a + b*(1-t) = 0 := by
    apply (mul_eq_zero.mp (_ : (1-b) * (t*a + b*(1-t)) = 0)).resolve_left hb1
    linear_combination ey.1 + b * ey.2.2
  have hB : t*(1-a) + (1-c)*(1-t) = 0 := by
    apply (mul_eq_zero.mp (_ : c * (t*(1-a) + (1-c)*(1-t)) = 0)).resolve_left hc0
    linear_combination ex.2.1 + (1-c) * ex.2.2
  have ht1 : 1-t ≠ 0 := by
    intro h
    have : t = 1 := by linarith
    exact ha (by simpa [this] using hA)
  have rel : (1-t) * (b*(1-a) - a*(1-c)) = 0 := by
    linear_combination (1-a) * hA - a * hB
  rw [div_eq_iff (mul_ne_zero ha (sub_ne_zero.mpr hc.symm)), one_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp rel).resolve_left ht1)
