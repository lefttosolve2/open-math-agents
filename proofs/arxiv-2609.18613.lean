import OMAStatements.S_arxiv_2609_18613

open OMA.S_arxiv_2609_18613 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro b1 b2 h1 h12
  refine ⟨max 1 (max ((40:ℝ) ^ (1 / (b1 - 1))) ((40:ℝ) ^ (1 / (b2 - b1)))), le_max_left _ _, ?_⟩
  intro N hN a ha
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  have hNa : (40:ℝ) ^ (1 / (b1 - 1)) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNb : (40:ℝ) ^ (1 / (b2 - b1)) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hu : (40:ℝ) ≤ N ^ (b1 - 1) := by
    have := Real.rpow_le_rpow (by positivity) hNa (by linarith : (0:ℝ) ≤ b1 - 1)
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one] at this
  have hd : (40:ℝ) ≤ N ^ (b2 - b1) := by
    have := Real.rpow_le_rpow (by positivity) hNb (by linarith : (0:ℝ) ≤ b2 - b1)
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one] at this
  have hv : N ^ (b2 - 1) = N ^ (b2 - b1) * N ^ (b1 - 1) := by
    rw [← Real.rpow_add hN0]; ring_nf
  set u := N ^ (b1 - 1) with hu_def
  set d := N ^ (b2 - b1)
  have h1' : (N * a) ^ (b1 - 1) = u * a ^ (b1 - 1) := Real.mul_rpow hN0.le ha.le
  have h2' : (N * N * a) ^ (b1 - 1) = u * u * a ^ (b1 - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have h3' : (N * a) ^ (b2 - 1) = N ^ (b2 - 1) * a ^ (b2 - 1) := Real.mul_rpow hN0.le ha.le
  have h4' : (N * N * a) ^ (b2 - 1) = N ^ (b2 - 1) * N ^ (b2 - 1) * a ^ (b2 - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have hA : 0 < a ^ (b1 - 1) := Real.rpow_pos_of_pos ha _
  have hB : 0 < a ^ (b2 - 1) := Real.rpow_pos_of_pos ha _
  set A := a ^ (b1 - 1)
  set B := a ^ (b2 - 1)
  have hdet : (linearization b1 b2 a (N * a) (N * N * a)).det
      = b1 * b2 * A * B * (u * (d*u)^2 - u^2 * (d*u) - (d*u)^2 + u^2 + d*u - u) := by
    simp only [linearization, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    rw [h1', h2', h3', h4', hv]; ring
  rw [hdet, h1', h4', hv]
  have key : (9/10:ℝ) * (u * (d*u)^2) ≤ u * (d*u)^2 - u^2 * (d*u) - (d*u)^2 + u^2 + d*u - u := by
    have hu0 : 0 < u := by linarith
    have e1 : u^2 * (d*u) * 40 ≤ u * (d*u)^2 := by
      have : u^2*(d*u)*40 = u*(d*u)*(40*u) := by ring
      rw [this]; have : u*(d*u)^2 = u*(d*u)*(d*u) := by ring
      rw [this]; apply mul_le_mul_of_nonneg_left; nlinarith; positivity
    have e2 : (d*u)^2 * 40 ≤ u * (d*u)^2 := by
      have := mul_le_mul_of_nonneg_left hu (sq_nonneg (d*u))
      nlinarith
    nlinarith
  have hpos : 0 < b1 * b2 * A * B := by
    have : 0 < b1 := by linarith
    have : 0 < b2 := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_left key hpos.le]
