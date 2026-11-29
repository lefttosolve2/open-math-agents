import OMAStatements.S_mo_90740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90740.main) := by
  intro hmain
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j _ => if j = 0 then (1 / 2 : ℂ) else 0
  have h := hmain 3 3 (by norm_num) (by norm_num) B
  have hB : ∀ j k, ‖B j k‖ = if j = 0 then 1 / 2 else 0 := by
    intro j k
    by_cases hj : j = 0 <;> simp [B, hj]
  have h1 : (3 / 2 : ℝ) ≤ ⨆ j : Fin 3, ∑ k : Fin 3, ‖B j k‖ := by
    have h0 : ∑ k : Fin 3, ‖B 0 k‖ = 3 / 2 := by
      simp only [hB]
      norm_num [Fin.sum_univ_succ]
    rw [← h0]
    exact le_ciSup (f := fun j : Fin 3 => ∑ k : Fin 3, ‖B j k‖) (Set.finite_range _).bddAbove 0
  have h2 : (1 / 2 : ℝ) ≤ ⨅ k : Fin 3, ∑ j : Fin 3, ‖B j k‖ := by
    apply le_ciInf
    intro k
    simp only [hB]
    norm_num [Fin.sum_univ_succ]
  have h3 : (⨆ i : Fin 3, (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues i) ≤ 3 / 4 := by
    apply ciSup_le
    intro i
    have hnn := fun j => Matrix.eigenvalues_self_mul_conjTranspose_nonneg B j
    have htrace := Matrix.IsHermitian.trace_eq_sum_eigenvalues
      (Matrix.isHermitian_mul_conjTranspose_self B)
    have hsum : ∑ j : Fin 3, (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues j = 3 / 4 := by
      have htr2 : (B * B.conjTranspose).trace = ((3 / 4 : ℝ) : ℂ) := by
        simp [Matrix.trace, Matrix.mul_apply, B, Fin.sum_univ_succ]
        rw [map_ofNat]
        norm_num
      have hre := congrArg Complex.re htrace
      rw [htr2] at hre
      simpa [Complex.re_sum] using hre.symm
    calc _ ≤ ∑ j : Fin 3, (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues j :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      _ = 3 / 4 := hsum
  linarith
