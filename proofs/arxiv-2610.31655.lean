import OMAStatements.S_arxiv_2610_31655

open OMA.S_arxiv_2610_31655

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hEE hEX hEXdiag i j hi hj
  have hEE_rev : ∀ a b, b < a → a < m → E a * E b = q • (E b * E a) := by
    intro a b hba ha
    have h := hEE b a hba ha
    have h1 := congrArg (fun z : A => q • z) h
    simpa [smul_smul, mul_inv_cancel₀ hq] using h1.symm
  induction j with
  | zero =>
    simp only [numerator, smul_zero, sub_zero]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [le_refl, ↓reduceIte]
      have h0 := hEXdiag 0 hj
      simp only [numerator, smul_zero, add_zero] at h0
      rw [← mul_assoc, h0, smul_mul_assoc, mul_assoc]
    · have h0i : 0 < i := Nat.pos_of_ne_zero hi0
      have hnotle : ¬ i ≤ 0 := by omega
      simp only [hnotle, ↓reduceIte]
      calc E i * (X 0 * E 0)
          = (E i * X 0) * E 0 := (mul_assoc _ _ _).symm
        _ = (X 0 * E i) * E 0 := by rw [hEX i 0 hi hj hi0]
        _ = X 0 * (E i * E 0) := mul_assoc _ _ _
        _ = X 0 * (q • (E 0 * E i)) := by rw [hEE_rev i 0 h0i hi]
        _ = q • (X 0 * E 0 * E i) := by rw [mul_smul_comm, mul_assoc]
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_lt hj
    have hih := ih hj'
    change E i * (X (j + 1) * E (j + 1) - q⁻¹ • numerator q X E (j + 1)) =
      (if i ≤ j + 1 then q⁻¹ else q) • ((X (j + 1) * E (j + 1) - q⁻¹ • numerator q X E (j + 1)) * E i)
    rw [mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc]
    by_cases hij : i < j + 1
    · have hle1 : i ≤ j + 1 := le_of_lt hij
      have hle0 : i ≤ j := Nat.le_of_lt_succ hij
      simp only [hle1, ↓reduceIte]
      simp only [hle0, ↓reduceIte] at hih
      have hne : i ≠ j + 1 := ne_of_lt hij
      have hterm1 : E i * (X (j + 1) * E (j + 1)) = q⁻¹ • (X (j + 1) * E (j + 1) * E i) := by
        calc E i * (X (j + 1) * E (j + 1))
            = (E i * X (j + 1)) * E (j + 1) := (mul_assoc _ _ _).symm
          _ = (X (j + 1) * E i) * E (j + 1) := by rw [hEX i (j + 1) hi hj hne]
          _ = X (j + 1) * (E i * E (j + 1)) := mul_assoc _ _ _
          _ = X (j + 1) * (q⁻¹ • (E (j + 1) * E i)) := by rw [hEE i (j + 1) hij hj]
          _ = q⁻¹ • (X (j + 1) * E (j + 1) * E i) := by rw [mul_smul_comm, mul_assoc]
      rw [hterm1, hih, smul_sub]
    · by_cases heq : i = j + 1
      · subst heq
        have hnotle0 : ¬ j + 1 ≤ j := by omega
        simp only [le_refl, ↓reduceIte]
        simp only [hnotle0, ↓reduceIte] at hih
        have hdiag := hEXdiag (j + 1) hj
        have hterm1 : E (j + 1) * (X (j + 1) * E (j + 1)) =
            q⁻¹ • (X (j + 1) * E (j + 1) * E (j + 1)) +
              (1 - q⁻¹ * q⁻¹) • (numerator q X E (j + 1) * E (j + 1)) := by
          rw [← mul_assoc, hdiag, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
        rw [hterm1, hih, smul_smul, inv_mul_cancel₀ hq, one_smul, smul_sub, smul_smul]
        rw [sub_smul, one_smul]
        abel
      · have hgt : j + 1 < i := by omega
        have hnotle1 : ¬ i ≤ j + 1 := by omega
        have hnotle0 : ¬ i ≤ j := by omega
        simp only [hnotle1, ↓reduceIte]
        simp only [hnotle0, ↓reduceIte] at hih
        have hterm1 : E i * (X (j + 1) * E (j + 1)) = q • (X (j + 1) * E (j + 1) * E i) := by
          calc E i * (X (j + 1) * E (j + 1))
              = (E i * X (j + 1)) * E (j + 1) := (mul_assoc _ _ _).symm
            _ = (X (j + 1) * E i) * E (j + 1) := by rw [hEX i (j + 1) hi hj heq]
            _ = X (j + 1) * (E i * E (j + 1)) := mul_assoc _ _ _
            _ = X (j + 1) * (q • (E (j + 1) * E i)) := by rw [hEE_rev i (j + 1) hgt hi]
            _ = q • (X (j + 1) * E (j + 1) * E i) := by rw [mul_smul_comm, mul_assoc]
        rw [hterm1, hih, smul_sub, smul_smul, smul_smul, mul_comm q⁻¹ q]
