import OMAStatements.S_mo_409283

open OMA.S_mo_409283

theorem OMA.solution : type_of% @OMA.S_mo_409283.main := by
  intro E _ _ R u v hli
  have hu : u ≠ 0 := by
    have h0 := hli.ne_zero (0 : Fin 2)
    simpa using h0
  have huu : 0 < inner ℝ u u := real_inner_self_pos.mpr hu
  set w : E := inner ℝ u u • v - inner ℝ u v • u
  have hw : w ≠ 0 := by
    intro h0
    have hlin := Fintype.linearIndependent_iff.mp hli ![-inner ℝ u v, inner ℝ u u] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, neg_smul]
      rw [add_comm, ← sub_eq_add_neg]
      exact h0) (1 : Fin 2)
    simp at hlin
    exact hu hlin
  have hww : 0 < inner ℝ w w := real_inner_self_pos.mpr hw
  have hcalc : inner ℝ w w = inner ℝ u u * (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) := by
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_comm v u]
    ring
  have hden : 0 < inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2 := by
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sectional, div_pos_iff_of_pos_right hden]
  · simp only [sectional, div_lt_iff₀ hden, zero_mul]
  · simp only [sectional, LinearMap.neg_apply, inner_neg_left, neg_div]
  · simp only [LinearMap.neg_apply, norm_neg]
