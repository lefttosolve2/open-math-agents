import OMAStatements.S_mo_123189

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123189.main) := by
  intro h
  let a : Fin 2 → ℝ := fun _ => (Real.sqrt 2)⁻¹
  have ha : ∑ i : Fin 2, a i ^ 2 = 1 := by
    simp [a]
  have hmain := h 2 a ha 4 (by norm_num)
  have hrhs : ∫ z, Real.exp (-4 * z ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) = 1 / 3 := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num)]
    have hfun : (fun z : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 z • Real.exp (-4 * z ^ 2)) =
        fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 2 : ℝ) * z ^ 2) := by
      ext z
      simp only [ProbabilityTheory.gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfun, MeasureTheory.integral_const_mul, integral_gaussian]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have harg : (2 * Real.pi)⁻¹ * (Real.pi / (9 / 2)) = (1 / 3 : ℝ) ^ 2 := by
      field_simp [hpi.ne']
      ring
    rw [harg, Real.sqrt_sq (by norm_num)]
  have hlhs : (1 / 2 : ℝ) ≤
      (∑ ε : Fin 2 → Bool, Real.exp (-4 * (∑ i : Fin 2, a i * (if ε i then 1 else -1)) ^ 2)) /
        2 ^ 2 := by
    have hsum : (2 : ℝ) ≤
        ∑ ε : Fin 2 → Bool, Real.exp (-4 * (∑ i : Fin 2, a i * (if ε i then 1 else -1)) ^ 2) := by
      let ε1 : Fin 2 → Bool := ![true, false]
      let ε2 : Fin 2 → Bool := ![false, true]
      have hsub : ({ε1, ε2} : Finset (Fin 2 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ∑ ε ∈ ({ε1, ε2} : Finset (Fin 2 → Bool)),
            Real.exp (-4 * (∑ i : Fin 2, a i * (if ε i then 1 else -1)) ^ 2) ≤
          ∑ ε : Fin 2 → Bool,
            Real.exp (-4 * (∑ i : Fin 2, a i * (if ε i then 1 else -1)) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
      have h12 : ε1 ≠ ε2 := by
        intro heq
        exact absurd (congrFun heq 0) (by decide)
      rw [Finset.sum_pair h12] at hle
      have hv1 : Real.exp (-4 * (∑ i : Fin 2, a i * (if ε1 i then 1 else -1)) ^ 2) = 1 := by
        simp [ε1, a, Fin.sum_univ_two]
      have hv2 : Real.exp (-4 * (∑ i : Fin 2, a i * (if ε2 i then 1 else -1)) ^ 2) = 1 := by
        simp [ε2, a, Fin.sum_univ_two]
      linarith
    linarith
  linarith
