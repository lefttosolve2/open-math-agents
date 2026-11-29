import OMAStatements.S_mo_435945

open scoped ComplexOrder MatrixOrder

private lemma half_le_iSup_eigenvalues {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) (htr : (1 : ℝ) ≤ M.trace.re) :
    (1 / 2 : ℝ) ≤ ⨆ i, hM.eigenvalues i := by
  have hsum : M.trace = ∑ i, (hM.eigenvalues i : ℂ) := hM.trace_eq_sum_eigenvalues
  have hre : M.trace.re = hM.eigenvalues 0 + hM.eigenvalues 1 := by
    rw [hsum]
    simp [Fin.sum_univ_two]
  have hbdd : BddAbove (Set.range hM.eigenvalues) := (Set.finite_range _).bddAbove
  have h0 : hM.eigenvalues 0 ≤ ⨆ i, hM.eigenvalues i := le_ciSup hbdd 0
  have h1 : hM.eigenvalues 1 ≤ ⨆ i, hM.eigenvalues i := le_ciSup hbdd 1
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435945.main) := by
  intro hmain
  obtain ⟨C, hC⟩ := hmain 2
  set t : ℝ := 1 / (|C| + 3) with ht_def
  have ht_pos : 0 < t := by
    rw [ht_def]
    positivity
  have hden_pos : 0 < |C| + 3 := by positivity
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, ((t ^ 2 : ℝ) : ℂ)]
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (t : ℂ)]
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  have hA : A.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact zero_le_one
    · simp [Complex.le_def, -Complex.ofReal_pow, sq_nonneg]
  have hS : S.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact zero_le_one
    · simp [Complex.le_def, ht_pos.le]
  have hH : H.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact zero_le_one
    · exact le_rfl
  have hA_ne : A ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 0) 0
    simp [A] at this
  have hH_ne : H ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 0) 0
    simp [H] at this
  have hSS : S * S = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, A, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hsqrtA : CFC.sqrt A = S := by
    rw [CFC.sqrt_eq_iff A S (Matrix.nonneg_iff_posSemidef.mpr hA)
      (Matrix.nonneg_iff_posSemidef.mpr hS)]
    exact hSS
  have hSHS : S * H * S = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, H, Matrix.mul_apply, Fin.sum_univ_two]
  have hHH : H * H = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hsqrtH : CFC.sqrt H = H := by
    rw [CFC.sqrt_eq_iff H H (Matrix.nonneg_iff_posSemidef.mpr hH)
      (Matrix.nonneg_iff_posSemidef.mpr hH)]
    exact hHH
  have hineq := hC A H hA hH hA_ne hH_ne
  rw [hsqrtA, hSHS, hsqrtH] at hineq
  have htrA : A.trace = 1 + ((t ^ 2 : ℝ) : ℂ) := by
    simp [A, Matrix.trace, Fin.sum_univ_two]
  have htrH : H.trace = 1 := by
    simp [H, Matrix.trace, Fin.sum_univ_two]
  have hlhs : (A.trace + H.trace - 2 * H.trace).re = t ^ 2 := by
    rw [htrA, htrH]
    simp [-Complex.ofReal_pow]
    ring
  have hfrob : (∑ i : Fin 2, ∑ j : Fin 2, ‖(A - H) i j‖ ^ 2) = t ^ 4 := by
    simp [A, H, Fin.sum_univ_two, Complex.norm_real]
    ring
  have hmA : (1 / 2 : ℝ) ≤ ⨆ i, hA.isHermitian.eigenvalues i := by
    apply half_le_iSup_eigenvalues hA.isHermitian
    rw [htrA]
    simp [-Complex.ofReal_pow, sq_nonneg]
  have hmH : (1 / 2 : ℝ) ≤ ⨆ i, hH.isHermitian.eigenvalues i := by
    apply half_le_iSup_eigenvalues hH.isHermitian
    rw [htrH]
    simp
  set m : ℝ := min (⨆ i, hA.isHermitian.eigenvalues i) (⨆ i, hH.isHermitian.eigenvalues i)
  have hm : (1 / 2 : ℝ) ≤ m := le_min hmA hmH
  have hm_pos : 0 < m := by linarith
  rw [hlhs, hfrob] at hineq
  have hmul : t ^ 2 * m ≤ C * t ^ 4 := (le_div_iff₀ hm_pos).mp hineq
  have h1 : t ^ 2 * (1 / 2 : ℝ) ≤ C * t ^ 4 := by nlinarith
  have h2 : (1 / 2 : ℝ) ≤ C * t ^ 2 := by
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    nlinarith
  have ht_mul : t * (|C| + 3) = 1 := by
    rw [ht_def]
    field_simp
  have hC_le : C ≤ |C| := le_abs_self C
  have ht_le : t ≤ 1 / 3 := by
    rw [ht_def]
    have : (3 : ℝ) ≤ |C| + 3 := by linarith [abs_nonneg C]
    exact one_div_le_one_div_of_le (by norm_num) this
  have hCt : C * t ≤ 1 := by
    have : C * t ≤ (|C| + 3) * t := by nlinarith
    linarith
  nlinarith
