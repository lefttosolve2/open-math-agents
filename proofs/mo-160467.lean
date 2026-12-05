import OMAStatements.S_mo_160467

lemma mo160467_vecMul_fin2_zero_iff (x y a b c d : ℂ) :
    Matrix.vecMul ![x, y] !![a, c; b, d] = 0 ↔ x * a + y * b = 0 ∧ x * c + y * d = 0 := by
  constructor
  · intro h
    constructor
    · have hh := congr_fun h 0
      simpa [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] using hh
    · have hh := congr_fun h 1
      simpa [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] using hh
  · rintro ⟨h0, h1⟩
    ext k
    fin_cases k
    · simpa [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] using h0
    · simpa [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] using h1

lemma mo160467_matrix_kernel_exists_iff (a b c d : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ Matrix.vecMul v !![a, c; b, d] = 0) ↔
      ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ x * a + y * b = 0 ∧ x * c + y * d = 0 := by
  constructor
  · rintro ⟨v, hvne, hv0⟩
    refine ⟨v 0, v 1, ?_, ?_, ?_⟩
    · by_contra h
      have hv0z : v 0 = 0 := by
        by_contra hz
        exact h (Or.inl hz)
      have hv1z : v 1 = 0 := by
        by_contra hz
        exact h (Or.inr hz)
      apply hvne
      ext k
      fin_cases k
      · exact hv0z
      · exact hv1z
    · have hh := congr_fun hv0 0
      simpa [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] using hh
    · have hh := congr_fun hv0 1
      simpa [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] using hh
  · rintro ⟨x, y, hxy, h0, h1⟩
    refine ⟨![x, y], ?_, ?_⟩
    · intro hv
      cases hxy with
      | inl hx => exact hx (congr_fun hv 0)
      | inr hy => exact hy (congr_fun hv 1)
    · exact (mo160467_vecMul_fin2_zero_iff x y a b c d).2 ⟨h0, h1⟩

lemma mo160467_det_zero_iff_kernel (a b c d : ℂ) :
    a * d - b * c = 0 ↔
      ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ x * a + y * b = 0 ∧ x * c + y * d = 0 := by
  have hm : (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ Matrix.vecMul v !![a, c; b, d] = 0) ↔
      Matrix.det !![a, c; b, d] = 0 := by
    simpa [and_comm] using (Matrix.exists_vecMul_eq_zero_iff (M := !![a, c; b, d]))
  rw [Matrix.det_fin_two_of] at hm
  rw [mo160467_matrix_kernel_exists_iff a b c d] at hm
  have hc : a * d - b * c = a * d - c * b := by ring
  rw [hc]
  exact hm.symm

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _hα _hβ _hi _hj _hij
  constructor
  · ring
  · have hid :
        α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
          (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by
      ring
    rw [hid]
    have hk := mo160467_det_zero_iff_kernel (α ^ i - 1) (β ^ i - 1) (α ^ j - 1) (β ^ j - 1)
    constructor
    · intro hdet
      obtain ⟨c₁, c₂, hc, hi_eq, hj_eq⟩ := hk.mp hdet
      refine ⟨c₁, c₂, hc, ?_, ?_⟩
      · linear_combination hi_eq
      · linear_combination hj_eq
    · rintro ⟨c₁, c₂, hc, hi_eq, hj_eq⟩
      apply hk.mpr
      refine ⟨c₁, c₂, hc, ?_, ?_⟩
      · linear_combination hi_eq
      · linear_combination hj_eq
