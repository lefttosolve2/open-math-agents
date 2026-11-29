import OMAStatements.S_mo_172216

open Matrix

private lemma mo172216_vecMul_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) :
    v ᵥ* M = Mᵀ *ᵥ v := by
  conv_lhs => rw [← Matrix.transpose_transpose M]
  exact Matrix.vecMul_transpose Mᵀ v

private lemma mo172216_isUnit_R {n m : ℕ} {A B : Matrix (Fin n) (Fin m) ℝ}
    (hP : (1 - A * Aᵀ).PosDef) (hQ : (1 - B * Bᵀ).PosDef) :
    IsUnit (1 - A * Bᵀ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [← sub_eq_zero]
  set z := x - y
  have hz : (1 - A * Bᵀ) *ᵥ z = 0 := by
    rw [mulVec_sub, hxy, sub_self]
  by_contra hz0
  have hzeq : z = A *ᵥ (Bᵀ *ᵥ z) := by
    have h1 : z - (A * Bᵀ) *ᵥ z = 0 := by
      simpa [sub_mulVec, one_mulVec] using hz
    rw [sub_eq_zero, ← Matrix.mulVec_mulVec] at h1
    exact h1
  have hPpos : 0 < z ⬝ᵥ ((1 - A * Aᵀ) *ᵥ z) := by
    simpa using hP.dotProduct_mulVec_pos hz0
  have hQpos : 0 < z ⬝ᵥ ((1 - B * Bᵀ) *ᵥ z) := by
    simpa using hQ.dotProduct_mulVec_pos hz0
  have hdotA : z ⬝ᵥ ((A * Aᵀ) *ᵥ z) = (Aᵀ *ᵥ z) ⬝ᵥ (Aᵀ *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, mo172216_vecMul_eq]
  have hdotB : z ⬝ᵥ ((B * Bᵀ) *ᵥ z) = (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, mo172216_vecMul_eq]
  have hdotAB : z ⬝ᵥ z = (Aᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) := by
    nth_rw 2 [hzeq]
    rw [Matrix.dotProduct_mulVec, mo172216_vecMul_eq]
  have hAlt : (Aᵀ *ᵥ z) ⬝ᵥ (Aᵀ *ᵥ z) < z ⬝ᵥ z := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, hdotA] at hPpos
    linarith only [hPpos]
  have hBlt : (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) < z ⬝ᵥ z := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, hdotB] at hQpos
    linarith only [hQpos]
  have hAnn : 0 ≤ (Aᵀ *ᵥ z) ⬝ᵥ (Aᵀ *ᵥ z) := by
    simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg ((Aᵀ *ᵥ z) i)
  have hBnn : 0 ≤ (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) := by
    simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg ((Bᵀ *ᵥ z) i)
  have hcs : ((Aᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z)) ^ 2 ≤
      ((Aᵀ *ᵥ z) ⬝ᵥ (Aᵀ *ᵥ z)) * ((Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z)) := by
    simpa [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Aᵀ *ᵥ z) (Bᵀ *ᵥ z)
  have hmul : ((Aᵀ *ᵥ z) ⬝ᵥ (Aᵀ *ᵥ z)) * ((Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z)) < (z ⬝ᵥ z) ^ 2 := by
    nlinarith
  rw [← hdotAB] at hcs
  linarith only [hcs, hmul]

private lemma mo172216_cauchy_schwarz {n m : ℕ} {A B : Matrix (Fin n) (Fin m) ℝ}
    (hP : (1 - A * Aᵀ).PosDef) (hR : IsUnit (1 - A * Bᵀ)) :
    let P := 1 - A * Aᵀ
    let R := 1 - A * Bᵀ
    let C := R⁻¹ * P * (1 - B * Aᵀ)⁻¹
    R⁻¹.trace ^ 2 ≤ P⁻¹.trace * C.trace := by
  intro P R C
  by_cases hn : n = 0
  · subst hn
    simp [Matrix.trace_eq_zero_of_isEmpty]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hPinv : P⁻¹.PosDef := hP.inv
    have hp_pos : 0 < P⁻¹.trace := hPinv.trace_pos
    have hP_unit : IsUnit P := hP.isUnit
    have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP_unit)
    have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP_unit)
    have hPsymm : Pᵀ = P := hP.isHermitian.eq
    have hRt_eq : 1 - B * Aᵀ = Rᵀ := by
      simp [R, Matrix.transpose_sub, Matrix.transpose_mul]
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * P⁻¹.trace - 2 * t * R⁻¹.trace + C.trace := by
      intro t
      set X : Matrix (Fin n) (Fin n) ℝ := t • 1 - P * (1 - B * Aᵀ)⁻¹
      have hXT : Xᵀ = t • 1 - R⁻¹ * P := by
        simp only [X, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.transpose_mul, hPsymm, hRt_eq, Matrix.transpose_nonsing_inv,
          Matrix.transpose_transpose]
      have hpos : (Xᵀ * P⁻¹ * X).PosSemidef := by
        simpa using hPinv.posSemidef.conjTranspose_mul_mul_same X
      have htr : 0 ≤ (Xᵀ * P⁻¹ * X).trace := hpos.trace_nonneg
      have hX_expand : Xᵀ * P⁻¹ * X =
          (t ^ 2) • P⁻¹ - t • R⁻¹ - t • R⁻¹ᵀ + C := by
        rw [hXT]
        simp only [X, C, hRt_eq]
        calc
          (t • 1 - R⁻¹ * P) * P⁻¹ * (t • 1 - P * Rᵀ⁻¹)
              = (t • P⁻¹ - R⁻¹ * (P * P⁻¹)) * (t • 1 - P * Rᵀ⁻¹) := by
                simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc]
          _ = (t • P⁻¹ - R⁻¹) * (t • 1 - P * Rᵀ⁻¹) := by rw [hPP, mul_one]
          _ = t • (t • P⁻¹) - t • (P⁻¹ * P * Rᵀ⁻¹) - (t • R⁻¹ - R⁻¹ * P * Rᵀ⁻¹) := by
                simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc,
                  smul_sub]
                abel
          _ = (t ^ 2) • P⁻¹ - t • R⁻¹ - t • R⁻¹ᵀ + R⁻¹ * P * Rᵀ⁻¹ := by
                rw [hPP', one_mul, smul_smul, ← sq, Matrix.transpose_nonsing_inv]
                abel
      rw [hX_expand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_transpose] at htr
      simp only [smul_eq_mul] at htr
      linarith only [htr]
    have hspec := hquad (R⁻¹.trace / P⁻¹.trace)
    have hcalc : (R⁻¹.trace / P⁻¹.trace) ^ 2 * P⁻¹.trace -
        2 * (R⁻¹.trace / P⁻¹.trace) * R⁻¹.trace + C.trace =
        (P⁻¹.trace * C.trace - R⁻¹.trace ^ 2) / P⁻¹.trace := by
      field_simp
      ring
    rw [hcalc, div_nonneg_iff] at hspec
    rcases hspec with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith only [hnum]
    · linarith only [hp_pos, hden]

private lemma mo172216_hua {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (hP : (1 - A * Aᵀ).PosDef) :
    let P := 1 - A * Aᵀ
    let Q := 1 - B * Bᵀ
    let R := 1 - A * Bᵀ
    Rᵀ * P⁻¹ * R = Q + (A - B) * (A - B)ᵀ + (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ := by
  intro P Q R
  have hP_unit : IsUnit P := hP.isUnit
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP_unit)
  have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP_unit)
  have hRtP : Rᵀ - P = (A - B) * Aᵀ := by
    simp only [R, P, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.transpose_transpose]
    rw [Matrix.sub_mul]
    abel
  have hRP : R - P = A * (A - B)ᵀ := by
    simp only [R, P, Matrix.transpose_sub]
    rw [Matrix.mul_sub]
    abel
  have h1 : (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ = (Rᵀ - P) * P⁻¹ * (R - P) := by
    calc
      (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ
          = ((A - B) * Aᵀ) * P⁻¹ * (A * (A - B)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (Rᵀ - P) * P⁻¹ * (R - P) := by rw [← hRtP, ← hRP]
  have h2 : (Rᵀ - P) * P⁻¹ * (R - P) = Rᵀ * P⁻¹ * R - Rᵀ - R + P := by
    calc
      (Rᵀ - P) * P⁻¹ * (R - P)
          = (Rᵀ * P⁻¹ - P * P⁻¹) * (R - P) := by rw [sub_mul]
      _ = (Rᵀ * P⁻¹ - 1) * (R - P) := by rw [hPP]
      _ = Rᵀ * P⁻¹ * R - Rᵀ * (P⁻¹ * P) - (R - P) := by
            simp only [mul_sub, sub_mul, one_mul, mul_assoc]
            abel
      _ = Rᵀ * P⁻¹ * R - Rᵀ - R + P := by
            rw [hPP', mul_one]
            abel
  have h3 : Q + (A - B) * (A - B)ᵀ = Rᵀ + R - P := by
    simp only [Q, R, P, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h1, h2, h3]
  abel

private lemma mo172216_diag_eq {n : ℕ} (X Q : Matrix (Fin n) (Fin n) ℝ)
    (hXT : Xᵀ = X) (i : Fin n) :
    (X * Q * X) i i = star (X *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (Q *ᵥ (X *ᵥ Pi.single i 1)) := by
  have h1 : (X * Q * X) i i = (Pi.single i (1 : ℝ)) ⬝ᵥ ((X * Q * X) *ᵥ Pi.single i 1) := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have h2 : (Pi.single i (1 : ℝ)) ⬝ᵥ (X *ᵥ (Q *ᵥ (X *ᵥ Pi.single i 1))) =
      (Xᵀ *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (Q *ᵥ (X *ᵥ Pi.single i 1)) := by
    rw [Matrix.dotProduct_mulVec, mo172216_vecMul_eq]
  rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, hXT, star_trivial]

private lemma mo172216_XQ_zero {n : ℕ} (X Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hXT : Xᵀ = X) (htr : (X * Q * X).trace = 0) :
    X = 0 := by
  have hdiag_nn : ∀ i : Fin n, 0 ≤ (X * Q * X) i i := by
    intro i
    have h := hQ.posSemidef.dotProduct_mulVec_nonneg (X *ᵥ Pi.single i 1)
    rwa [← mo172216_diag_eq X Q hXT i] at h
  have hsum_zero : ∑ i : Fin n, (X * Q * X) i i = 0 := by
    simpa [Matrix.trace] using htr
  have hdiag_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hdiag_nn i).mp hsum_zero
  ext j i
  have hi := hdiag_zero i (Finset.mem_univ i)
  have hcol : star (X *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (Q *ᵥ (X *ᵥ Pi.single i 1)) = 0 := by
    rwa [← mo172216_diag_eq X Q hXT i]
  have hvec0 : X *ᵥ Pi.single i (1 : ℝ) = 0 := by
    by_contra hne
    have hpos := hQ.dotProduct_mulVec_pos hne
    rw [hcol] at hpos
    exact lt_irrefl 0 hpos
  have hj := congr_fun hvec0 j
  simpa [Matrix.mulVec_single] using hj

theorem OMA.solution : type_of% @OMA.S_mo_172216.main := by
  intro n m A B hP hQ P Q R C L K
  have hR_unit : IsUnit R := mo172216_isUnit_R hP hQ
  have hRt_eq : 1 - B * Aᵀ = Rᵀ := by
    simp [R, Matrix.transpose_sub, Matrix.transpose_mul]
  have hRt_unit : IsUnit Rᵀ := by
    rw [Rᵀ.isUnit_iff_isUnit_det, Matrix.det_transpose, ← R.isUnit_iff_isUnit_det]
    exact hR_unit
  have hP_unit : IsUnit P := hP.isUnit
  have hQ_unit : IsUnit Q := hQ.isUnit
  have hRR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (R.isUnit_iff_isUnit_det.mp hR_unit)
  have hRtRti : Rᵀ⁻¹ * Rᵀ = 1 := Matrix.nonsing_inv_mul Rᵀ (Rᵀ.isUnit_iff_isUnit_det.mp hRt_unit)
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP_unit)
  have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ_unit)
  have hQQ' : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ_unit)
  have hPsymm : Pᵀ = P := hP.isHermitian.eq
  have hQsymm : Qᵀ = Q := hQ.isHermitian.eq
  have hQinv_symm : Q⁻¹ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQsymm]
  have hCsymm : Cᵀ = C := by
    simp only [C, hRt_eq, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, hPsymm, mul_assoc]
  have hC_inv : C * (Rᵀ * P⁻¹ * R) = 1 := by
    simp only [C, hRt_eq]
    calc
      R⁻¹ * P * Rᵀ⁻¹ * (Rᵀ * P⁻¹ * R)
          = R⁻¹ * P * (Rᵀ⁻¹ * Rᵀ) * P⁻¹ * R := by simp only [mul_assoc]
      _ = R⁻¹ * (P * P⁻¹) * R := by rw [hRtRti, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hPP, mul_one, hRR]
  have hHua : Rᵀ * P⁻¹ * R =
      Q + (A - B) * (A - B)ᵀ + (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ :=
    mo172216_hua A B hP
  have hC_eq : C = C * Q * C + C * (A - B) * (A - B)ᵀ * C +
      C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C := by
    have h0 : C = C * (Rᵀ * P⁻¹ * R) * C := by rw [hC_inv, one_mul]
    conv_lhs => rw [h0, hHua]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hK_trace : ((A - B)ᵀ * C ^ 2 * (A - B)).trace =
      (C * (A - B) * (A - B)ᵀ * C).trace := by
    rw [sq]
    have hmul : (A - B)ᵀ * (C * C) * (A - B) = ((A - B)ᵀ * C) * (C * (A - B)) := by
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hQinv_diff : Q⁻¹ - C - C * (A - B) * (A - B)ᵀ * C =
      (Q⁻¹ - C) * Q * (Q⁻¹ - C) + C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C := by
    have h1 : (Q⁻¹ - C) * Q * (Q⁻¹ - C) = Q⁻¹ - C - C + C * Q * C := by
      calc
        (Q⁻¹ - C) * Q * (Q⁻¹ - C)
            = (Q⁻¹ * Q - C * Q) * (Q⁻¹ - C) := by rw [sub_mul]
        _ = (1 - C * Q) * (Q⁻¹ - C) := by rw [hQQ']
        _ = Q⁻¹ - C - (C * (Q * Q⁻¹) - C * Q * C) := by
              simp only [sub_mul, mul_sub, one_mul, mul_assoc]
              abel
        _ = Q⁻¹ - C - C + C * Q * C := by
              rw [hQQ, mul_one]
              abel
    have hC_add : (C * Q * C + C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C) +
        C * (A - B) * (A - B)ᵀ * C = C := by
      conv_rhs => rw [hC_eq]
      abel
    have hC_sub : C * Q * C + C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C =
        C - C * (A - B) * (A - B)ᵀ * C := eq_sub_iff_add_eq.mpr hC_add
    calc
      Q⁻¹ - C - C * (A - B) * (A - B)ᵀ * C
          = Q⁻¹ - C - C + (C - C * (A - B) * (A - B)ᵀ * C) := by abel
      _ = Q⁻¹ - C - C + (C * Q * C + C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C) := by
            rw [hC_sub]
      _ = (Q⁻¹ - C - C + C * Q * C) + C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C := by abel
      _ = (Q⁻¹ - C) * Q * (Q⁻¹ - C) + C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C := by
            rw [h1]
  have hT1 : 0 ≤ P⁻¹.trace * C.trace - R⁻¹.trace ^ 2 :=
    sub_nonneg.mpr (mo172216_cauchy_schwarz hP hR_unit)
  have hPinv_ps : P⁻¹.PosSemidef := hP.inv.posSemidef
  have hPinv_tr : 0 ≤ P⁻¹.trace := hPinv_ps.trace_nonneg
  have hT2_ps : ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).PosSemidef := by
    have hXT : (Q⁻¹ - C)ᴴ = Q⁻¹ - C := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        hQinv_symm, hCsymm]
    have h := hQ.posSemidef.conjTranspose_mul_mul_same (Q⁻¹ - C)
    rwa [hXT] at h
  have hT2_tr : 0 ≤ ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace := hT2_ps.trace_nonneg
  have hT3_ps : (C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C).PosSemidef := by
    set Z : Matrix (Fin n) (Fin n) ℝ := A * (A - B)ᵀ * C
    have hZT : Zᴴ = C * (A - B) * Aᵀ := by
      simp only [Z, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hCsymm, Matrix.mul_assoc]
    have h := hPinv_ps.conjTranspose_mul_mul_same Z
    rw [hZT] at h
    simpa [Z, Matrix.mul_assoc] using h
  have hT3_tr : 0 ≤ (C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C).trace := hT3_ps.trace_nonneg
  have hLK : L - K = (P⁻¹.trace * C.trace - R⁻¹.trace ^ 2) +
      P⁻¹.trace * ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace +
      P⁻¹.trace * (C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C).trace := by
    have htr_diff : Q⁻¹.trace - C.trace - ((A - B)ᵀ * C ^ 2 * (A - B)).trace =
        ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace +
        (C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C).trace := by
      rw [hK_trace, ← Matrix.trace_sub, ← Matrix.trace_sub, hQinv_diff, Matrix.trace_add]
    dsimp only [L, K]
    calc
      P⁻¹.trace * Q⁻¹.trace - R⁻¹.trace ^ 2 -
          P⁻¹.trace * ((A - B)ᵀ * C ^ 2 * (A - B)).trace
          = (P⁻¹.trace * C.trace - R⁻¹.trace ^ 2) +
            P⁻¹.trace * (Q⁻¹.trace - C.trace - ((A - B)ᵀ * C ^ 2 * (A - B)).trace) := by ring
      _ = (P⁻¹.trace * C.trace - R⁻¹.trace ^ 2) +
            P⁻¹.trace * (((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace +
              (C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C).trace) := by rw [htr_diff]
      _ = (P⁻¹.trace * C.trace - R⁻¹.trace ^ 2) +
            P⁻¹.trace * ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace +
            P⁻¹.trace * (C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C).trace := by ring
  have hT2 : 0 ≤ P⁻¹.trace * ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace := mul_nonneg hPinv_tr hT2_tr
  have hT3 : 0 ≤ P⁻¹.trace * (C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C).trace :=
    mul_nonneg hPinv_tr hT3_tr
  refine ⟨?_, ⟨fun hLK_eq => ?_, fun hAB => ?_⟩⟩
  · exact sub_nonneg.mp (by rw [hLK]; exact add_nonneg (add_nonneg hT1 hT2) hT3)
  · by_cases hn : n = 0
    · subst hn
      ext i
      exact Fin.elim0 i
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hp_pos : 0 < P⁻¹.trace := hP.inv.trace_pos
      have hsum0 : (P⁻¹.trace * C.trace - R⁻¹.trace ^ 2) +
          P⁻¹.trace * ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace +
          P⁻¹.trace * (C * (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ * C).trace = 0 := by
        rw [← hLK, hLK_eq, sub_self]
      have h12 : (P⁻¹.trace * C.trace - R⁻¹.trace ^ 2) +
          P⁻¹.trace * ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace = 0 :=
        ((add_eq_zero_iff_of_nonneg (add_nonneg hT1 hT2) hT3).mp hsum0).1
      have hT2_zero : P⁻¹.trace * ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace = 0 :=
        ((add_eq_zero_iff_of_nonneg hT1 hT2).mp h12).2
      have hX_tr_zero : ((Q⁻¹ - C) * Q * (Q⁻¹ - C)).trace = 0 :=
        (mul_eq_zero.mp hT2_zero).resolve_left (ne_of_gt hp_pos)
      have hXT : (Q⁻¹ - C)ᵀ = Q⁻¹ - C := by
        simp only [Matrix.transpose_sub, hQinv_symm, hCsymm]
      have hX_zero : Q⁻¹ - C = 0 := mo172216_XQ_zero (Q⁻¹ - C) Q hQ hXT hX_tr_zero
      have hCQ : C = Q⁻¹ := (sub_eq_zero.mp hX_zero).symm
      have hRPR_eq_Q : Rᵀ * P⁻¹ * R = Q := by
        have h1 : Q⁻¹ * (Rᵀ * P⁻¹ * R) = 1 := by rwa [← hCQ]
        calc
          Rᵀ * P⁻¹ * R = Q * (Q⁻¹ * (Rᵀ * P⁻¹ * R)) := by rw [← mul_assoc, hQQ, one_mul]
          _ = Q := by rw [h1, mul_one]
      have hdiff_zero : (A - B) * (A - B)ᵀ + (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ = 0 := by
        have h := hHua.symm
        rw [hRPR_eq_Q] at h
        calc
          (A - B) * (A - B)ᵀ + (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ
              = Q + (A - B) * (A - B)ᵀ + (A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ - Q := by abel
          _ = Q - Q := by rw [h]
          _ = 0 := sub_self Q
      have htr_sum_zero : ((A - B) * (A - B)ᵀ).trace +
          ((A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ).trace = 0 := by
        rw [← Matrix.trace_add, hdiff_zero, Matrix.trace_zero]
      have hnn1 : 0 ≤ ((A - B) * (A - B)ᵀ).trace := by
        have h : ((A - B) * (A - B)ᴴ).PosSemidef := posSemidef_self_mul_conjTranspose (A - B)
        simpa using h.trace_nonneg
      have hnn2 : 0 ≤ ((A - B) * Aᵀ * P⁻¹ * A * (A - B)ᵀ).trace := by
        set W : Matrix (Fin n) (Fin n) ℝ := A * (A - B)ᵀ
        have hWT : Wᴴ = (A - B) * Aᵀ := by
          simp only [W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
            Matrix.transpose_transpose]
        have h := hPinv_ps.conjTranspose_mul_mul_same W
        rw [hWT] at h
        simpa [W, Matrix.mul_assoc] using h.trace_nonneg
      have htr1_zero : ((A - B) * (A - B)ᵀ).trace = 0 :=
        ((add_eq_zero_iff_of_nonneg hnn1 hnn2).mp htr_sum_zero).1
      have hAB_sub : A - B = 0 := by
        rw [← Matrix.trace_mul_conjTranspose_self_eq_zero_iff (A := A - B)]
        simpa using htr1_zero
      exact sub_eq_zero.mp hAB_sub
  · subst hAB
    have hQeq : Q = P := rfl
    have hReq : R = P := rfl
    dsimp only [L, K]
    simp only [hQeq, hReq, sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero,
      mul_zero]
    ring
