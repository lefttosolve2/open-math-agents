import OMAStatements.S_mo_287471

open OMA.S_mo_287471 Polynomial Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287471.main) := by
  intro h
  let a : Matrix (Fin 1) (Fin 1) ℂ[X] := diagonal fun _ => 1
  let d : Fin 1 → ℝ[X] := fun _ => X ^ 2 + 1
  let diag := diagonal fun i => (d i).map Complex.ofRealHom
  have ha (x : ℝ) : specialize x a = diagonal fun _ => (1 : ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [specialize, a]
  have hd (x : ℝ) : specialize x diag = diagonal fun _ => ((x ^ 2 + 1 : ℝ) : ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [specialize, diag, d]
  obtain ⟨u, hu⟩ := h 1 a d (by
    intro x
    rw [ha]
    apply isHermitian_diagonal_of_self_adjoint
    change star (fun _ : Fin 1 => (1 : ℂ)) = _
    funext i
    exact star_one ℂ) (by
    intro x
    rw [ha, hd]
    have hp : 0 < x ^ 2 + 1 := by positivity
    simp only [posCount, negCount, charpoly_diagonal, Fin.prod_univ_one, roots_X_sub_C]
    simp only [Multiset.filter_singleton, Complex.one_re, if_pos zero_lt_one,
      if_neg (not_lt_of_ge zero_le_one), Complex.ofReal_re, if_pos hp, if_neg hp.not_gt]
    exact ⟨le_rfl, le_rfl⟩)
  have hentry : (1 : ℂ[X]) = (u 0 0 * (X ^ 2 + 1)) * (polyAdjoint u 0 0) := by
    simpa [a, Matrix.mul_apply, d] using congrFun (congrFun hu 0) 0
  have hzero := congrArg (eval Complex.I) hentry
  simp [pow_two, Complex.I_mul_I] at hzero
