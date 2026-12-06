import OMAStatements.S_mo_478245

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478245.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 2 0
  set M : ℤ := ∑ B ∈ C, ∑ i, ∑ j, |B i j| with hM
  set D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![0, 1]
  set A : Matrix (Fin 2) (Fin 2) ℤ := ((2 * (M + 1) : ℤ)) • D
  have hsymm : A.IsSymm := by
    show ((((2 * (M + 1) : ℤ)) • D))ᵀ = ((2 * (M + 1) : ℤ)) • D
    rw [Matrix.transpose_smul, Matrix.diagonal_transpose]
  have hev : ∀ i, Even (A i i) := by
    intro i
    show Even ((((2 * (M + 1) : ℤ)) • D) i i)
    rw [Matrix.smul_apply, smul_eq_mul]
    exact even_two_mul _ |>.mul_right _
  have hdet : A.det = 0 := by
    simp [A, D, Matrix.det_fin_two]
  obtain ⟨B, hB, U, hU⟩ := hC A hsymm hev hdet
  have hBeq : B = ((2 * (M + 1) : ℤ)) • ((U⁻¹).val * D * (U⁻¹).valᵀ) := by
    have h1 : (U⁻¹).val * A * (U⁻¹).valᵀ = B := by
      rw [hU]
      have e1 : (U⁻¹).val * U.val = 1 := by simp
      have e2 : U.valᵀ * (U⁻¹).valᵀ = 1 := by
        rw [← Matrix.transpose_mul, e1, Matrix.transpose_one]
      calc (U⁻¹).val * (U.val * B * U.valᵀ) * (U⁻¹).valᵀ
          = ((U⁻¹).val * U.val) * B * (U.valᵀ * (U⁻¹).valᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = B := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    rw [← h1]
    simp only [A, Matrix.mul_smul, Matrix.smul_mul]
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  have hBne : B ≠ 0 := by
    intro h0
    rw [h0] at hU
    have := congrFun (congrFun hU 1) 1
    have h11 : A 1 1 = 2 * (M + 1) := by
      show (((2 * (M + 1) : ℤ)) • D) 1 1 = _
      rw [Matrix.smul_apply]; simp [D]
    simp at this
    linarith
  obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hBne (Matrix.ext hc)
  have hle : |B i j| ≤ M := by
    have h1 : |B i j| ≤ ∑ j', |B i j'| :=
      Finset.single_le_sum (f := fun j' => |B i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j', |B i j'| ≤ ∑ i', ∑ j', |B i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |B i' j'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
    have h3 : ∑ i', ∑ j', |B i' j'| ≤ M :=
      Finset.single_le_sum (f := fun B : Matrix (Fin 2) (Fin 2) ℤ => ∑ i', ∑ j', |B i' j'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))) hB
    linarith
  have hval : B i j = 2 * (M + 1) * ((U⁻¹).val * D * (U⁻¹).valᵀ) i j := by
    rw [hBeq]; simp
  set x := ((U⁻¹).val * D * (U⁻¹).valᵀ) i j
  have hx : x ≠ 0 := by
    intro hx0; rw [hx0] at hval; simp at hval; exact hij hval
  have : |B i j| = 2 * (M + 1) * |x| := by
    rw [hval, abs_mul, abs_of_pos (by linarith)]
  have : 1 ≤ |x| := Int.one_le_abs hx
  nlinarith
