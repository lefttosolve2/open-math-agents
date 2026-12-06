import OMAStatements.S_mo_460923

-- Problem: A property of the Riemannian metric on the symmetric space X_d = SL(d,R)/SO(d)
-- Upstream: formal-conjectures statements/mo-460923.lean:0 (declaration OMA.S_mo_460923.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation: the displacement of A is not minimised at the identity. With n = 2,
-- M = diag(4, 1/4) and A = [[0, -4], [1/4, 0]] (a conjugate of a quarter turn) we get
-- A M A^T = M, so the right side is 0, while A A^T = diag(16, 1/16) gives a positive left side.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  have hM : (Matrix.diagonal ![(4:ℝ), 1/4]) = !![(4:ℝ), 0; 0, 1/4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdetM : (Matrix.diagonal ![(4:ℝ), 1/4]).det = 1 := by
    rw [hM]; norm_num [Matrix.det_fin_two]
  have hpd : (Matrix.diagonal ![(4:ℝ), 1/4]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have key := h 2 !![(0:ℝ), -4; 1/4, 0] (Matrix.diagonal ![(4:ℝ), 1/4])
    (by norm_num [Matrix.det_fin_two]) ⟨hpd, hdetM⟩
  have hfix : !![(0:ℝ), -4; 1/4, 0] * Matrix.diagonal ![(4:ℝ), 1/4] *
      (!![(0:ℝ), -4; 1/4, 0]).transpose = Matrix.diagonal ![(4:ℝ), 1/4] := by
    rw [hM]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hAAt : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (!![(0:ℝ), -4; 1/4, 0] * 1 *
      (!![(0:ℝ), -4; 1/4, 0]).transpose) = !![(16:ℝ), 0; 0, 1/16] := by
    rw [inv_one, one_mul, mul_one]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hR : (Multiset.map (fun t => Real.log t ^ 2)
      (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.roots).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [Matrix.charpoly_one] at ht
    have ht1 : t = 1 := by
      have h2 := (Polynomial.mem_roots'.mp ht).2
      simpa [Polynomial.IsRoot, sub_eq_zero] using h2
    simp [ht1]
  have hL : Real.log 16 ^ 2 ≤ (Multiset.map (fun t => Real.log t ^ 2)
      (!![(16:ℝ), 0; 0, 1/16] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.roots).sum := by
    apply Multiset.single_le_sum
    · intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨t, -, rfl⟩ := hx
      positivity
    · rw [Multiset.mem_map]
      refine ⟨16, ?_, rfl⟩
      rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Matrix.charpoly_fin_two]
      norm_num [Polynomial.IsRoot, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
  simp only [OMA.S_mo_460923.distance] at key
  rw [hfix, Matrix.nonsing_inv_mul _ (by rw [hdetM]; exact isUnit_one), hAAt, hR] at key
  have hpos := Real.sqrt_pos.mpr (lt_of_lt_of_le (pow_pos hlog 2) hL)
  simp at key
  linarith
