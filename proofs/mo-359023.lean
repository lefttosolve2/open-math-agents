import OMAStatements.S_mo_359023

section

private noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℂ :=
  let r : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  Matrix.of fun i j => if i = 1 ∧ j = 1 then -r else r

private lemma hadamard2_unitary : hadamard2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hsqC : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [← mul_inv_rev, h]
    norm_num
  fin_cases i <;> fin_cases j <;>
    simp [hadamard2, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hsqC] <;>
    norm_num

private lemma hadamard2_sum :
    (2 * Real.sqrt 2 : ℝ) = ∑ i : Fin 2, ∑ j : Fin 2, ‖hadamard2 i j‖ := by
  simp [hadamard2, Fin.sum_univ_two, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (2 * Real.sqrt 2 : ℝ)
      = 2 * (Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹)) := by
          rw [mul_inv_cancel₀ hne, mul_one]
    _ = 4 * (Real.sqrt 2)⁻¹ := by
          rw [← mul_assoc (Real.sqrt 2), hsq]; ring
    _ = (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) := by ring

private lemma unitary_row_norm_sq (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 = 1 := by
  rw [Matrix.mem_unitaryGroup_iff] at hU
  have hdiag : (U * star U) i i = 1 := by
    rw [hU]
    simp
  have hre := congrArg Complex.re hdiag
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.add_re,
    Complex.one_re] at hre
  have hterm : ∀ j : Fin 2, (U i j * star (U i j)).re = ‖U i j‖ ^ 2 := by
    intro j
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hterm 0, hterm 1] at hre
  exact hre

end

theorem OMA.solution : type_of% @OMA.S_mo_359023.main := by
  refine ⟨?_, ?_⟩
  · exact ⟨hadamard2, hadamard2_unitary, hadamard2_sum⟩
  · rintro x ⟨U, hU, rfl⟩
    simp only [Fin.sum_univ_two, Fin.isValue]
    have h0 := unitary_row_norm_sq U hU 0
    have h1 := unitary_row_norm_sq U hU 1
    have hbound : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → a + b ≤ Real.sqrt 2 := by
      intro a b hab
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (a - b)]
    linarith [hbound ‖U 0 0‖ ‖U 0 1‖ h0, hbound ‖U 1 0‖ ‖U 1 1‖ h1]
