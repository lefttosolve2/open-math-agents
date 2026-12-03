import OMAStatements.S_mo_233082

namespace OMA.P_mo_233082

open OMA.S_mo_233082 Matrix

private lemma exists_posDef_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ P * P = A := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let s : Fin n → ℝ := fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  let P : Matrix (Fin n) (Fin n) ℝ := U * diagonal s * Uᵀ
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  have hU_t_unit : IsUnit Uᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact hU_unit.map Matrix.detMonoidHom
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hA.eigenvalues_pos i)
  have hP_pd : P.PosDef := by
    have hD_pd : (diagonal s).PosDef := Matrix.PosDef.diagonal hs_pos
    have h1 : (Uᵀ)ᴴ * diagonal s * Uᵀ = P := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [← h1]
    exact hD_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU_t_unit)
  have hP_sq : P * P = A := by
    have hdiag_sq : diagonal s * diagonal s = diagonal hA.isHermitian.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
    have hspec : A = U * diagonal hA.isHermitian.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.spectral_theorem
    calc
      P * P = U * diagonal s * (Uᵀ * U) * diagonal s * Uᵀ := by
        simp only [P, Matrix.mul_assoc]
      _ = U * (diagonal s * diagonal s) * Uᵀ := by
        rw [hU_mul', Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = A := by rw [hdiag_sq, ← hspec]
  exact ⟨P, hP_pd, hP_sq⟩

private lemma posDef_diag_mul_inv_diag_ge_one {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) (i : Fin n) :
    1 ≤ Y i i * Y⁻¹ i i := by
  obtain ⟨R, hR_pd, hR_sq⟩ := exists_posDef_sqrt hY
  have hR_symm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_pd.isHermitian.eq
  have hR_det : IsUnit R.det := hR_pd.isUnit.map Matrix.detMonoidHom
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hR_inv_symm : (R⁻¹)ᵀ = R⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hR_symm]
  have hY_inv : Y⁻¹ = R⁻¹ * R⁻¹ := by
    rw [← hR_sq, Matrix.mul_inv_rev]
  have hYii : Y i i = ∑ k : Fin n, (R k i) ^ 2 := by
    rw [← hR_sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : R i k = R k i := by
      have := congrFun (congrFun hR_symm k) i
      simpa [Matrix.transpose_apply] using this
    rw [hki, sq]
  have hYinv_ii : Y⁻¹ i i = ∑ k : Fin n, (R⁻¹ k i) ^ 2 := by
    rw [hY_inv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : R⁻¹ i k = R⁻¹ k i := by
      have := congrFun (congrFun hR_inv_symm k) i
      simpa [Matrix.transpose_apply] using this
    rw [hki, sq]
  have hone : (1 : ℝ) = ∑ k : Fin n, R k i * R⁻¹ k i := by
    have h1 : (Rᵀ * R⁻¹) i i = 1 := by rw [hR_symm, hR_mul_inv, Matrix.one_apply_eq]
    rw [← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun k => R k i) (fun k => R⁻¹ k i)
  rw [← hone, one_pow, ← hYii, ← hYinv_ii] at hcs
  exact hcs

private lemma best_pos {d : ℝ} (hd : 0 < d) : 0 < best d := by
  unfold best
  split_ifs with h
  · have hnn : 0 ≤ Real.sqrt (1 - 4 * d) := Real.sqrt_nonneg _
    linarith
  · exact Real.sqrt_pos.mpr hd

private lemma best_residual {d : ℝ} (hd : 0 < d) :
    best d + (best d)⁻¹ * d - 1 = max 0 (2 * Real.sqrt d - 1) := by
  unfold best
  split_ifs with h
  · have hsq : Real.sqrt (1 - 4 * d) ^ 2 = 1 - 4 * d := Real.sq_sqrt (by linarith)
    set b : ℝ := (1 + Real.sqrt (1 - 4 * d)) / 2
    have hb_pos : 0 < b := by
      have : 0 ≤ Real.sqrt (1 - 4 * d) := Real.sqrt_nonneg _
      dsimp only [b]
      linarith
    have hb_quad : b * b + d = b := by
      dsimp only [b]
      nlinarith
    have hres : b + b⁻¹ * d - 1 = 0 := by
      have hb_ne : b ≠ 0 := hb_pos.ne'
      field_simp [hb_ne]
      linarith
    have hsqrt_le : 2 * Real.sqrt d ≤ 1 := by
      have h1 : (2 * Real.sqrt d) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd.le]
        linarith
      nlinarith [Real.sqrt_nonneg d]
    rw [hres, max_eq_left (by linarith)]
  · push Not at h
    have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    have hres : Real.sqrt d + (Real.sqrt d)⁻¹ * d - 1 = 2 * Real.sqrt d - 1 := by
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
      field_simp [hs_pos.ne']
      linarith
    have hsqrt_gt : 1 < 2 * Real.sqrt d := by
      have h1 : (1 : ℝ) ^ 2 < (2 * Real.sqrt d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd.le]
        linarith
      nlinarith [Real.sqrt_nonneg d]
    rw [hres, max_eq_right (by linarith)]

theorem solution : ∀ (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℝ),
    A.PosDef → C.PosDef →
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      IsUnit T ∧ A = T * T.transpose ∧
      T.transpose * C * T = Matrix.diagonal d ∧ (∀ i, 0 < d i) ∧
      let B := T.transpose⁻¹ * Matrix.diagonal (best ∘ d) * T⁻¹
      B.PosDef ∧ loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → loss A B C T ≤ loss A X C T := by
  intro n A C hA hC
  obtain ⟨P, hP_pd, hP_sq⟩ := exists_posDef_sqrt hA
  have hP_symm : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP_pd.isHermitian.eq
  have hP_unit : IsUnit P := hP_pd.isUnit
  have hM_pd : (Pᵀ * C * P).PosDef := by
    have h1 : Pᴴ * C * P = Pᵀ * C * P := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← h1]
    exact hC.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hP_unit)
  let U : Matrix (Fin n) (Fin n) ℝ := hM_pd.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := hM_pd.isHermitian.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM_pd.isHermitian.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM_pd.isHermitian.eigenvectorUnitary
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  let T : Matrix (Fin n) (Fin n) ℝ := P * U
  have hT_unit : IsUnit T := hP_unit.mul hU_unit
  have hT_det : IsUnit T.det := hT_unit.map Matrix.detMonoidHom
  have hTt_det : IsUnit Tᵀ.det := by rw [Matrix.det_transpose]; exact hT_det
  have hT_mul_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  have hT_inv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det
  have hTt_mul_inv : Tᵀ * Tᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Tᵀ hTt_det
  have hTt_inv_mul : Tᵀ⁻¹ * Tᵀ = 1 := Matrix.nonsing_inv_mul Tᵀ hTt_det
  have hA_eq : A = T * Tᵀ := by
    symm
    calc
      T * Tᵀ = P * (U * Uᵀ) * Pᵀ := by
        simp only [T, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P * P := by rw [hU_mul, Matrix.mul_one, hP_symm]
      _ = A := hP_sq
  have hC_diag : Tᵀ * C * T = diagonal d := by
    have hspec := hM_pd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have h1 : Uᵀ * (Pᵀ * C * P) * U = diagonal d := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    calc
      Tᵀ * C * T = Uᵀ * (Pᵀ * C * P) * U := by
        simp only [T, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = diagonal d := h1
  have hd_pos : ∀ i, 0 < d i := fun i => hM_pd.eigenvalues_pos i
  have hC_eq : C = Tᵀ⁻¹ * diagonal d * T⁻¹ := by
    symm
    calc
      Tᵀ⁻¹ * diagonal d * T⁻¹ = (Tᵀ⁻¹ * Tᵀ) * C * (T * T⁻¹) := by
        rw [← hC_diag]
        simp only [Matrix.mul_assoc]
      _ = C := by rw [hTt_inv_mul, hT_mul_inv, Matrix.one_mul, Matrix.mul_one]
  let B : Matrix (Fin n) (Fin n) ℝ := Tᵀ⁻¹ * diagonal (best ∘ d) * T⁻¹
  have hT_inv_unit : IsUnit T⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hT_unit
  have hB_pd : B.PosDef := by
    have hDb_pd : (diagonal (best ∘ d)).PosDef :=
      Matrix.PosDef.diagonal fun i => best_pos (hd_pos i)
    have h1 : (T⁻¹)ᴴ * diagonal (best ∘ d) * T⁻¹ = B := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    rw [← h1]
    exact hDb_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hT_inv_unit)
  have hres_eq : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef →
      T⁻¹ * (A * X + X⁻¹ * C - 1) * T =
        (Tᵀ * X * T) + (Tᵀ * X * T)⁻¹ * diagonal d - 1 := by
    intro X _
    have hY_inv : (Tᵀ * X * T)⁻¹ = T⁻¹ * X⁻¹ * Tᵀ⁻¹ := by
      rw [Matrix.mul_inv_rev (Tᵀ * X) T, Matrix.mul_inv_rev Tᵀ X, Matrix.mul_assoc]
    rw [hA_eq, hC_eq, hY_inv]
    calc
      T⁻¹ * (T * Tᵀ * X + X⁻¹ * (Tᵀ⁻¹ * diagonal d * T⁻¹) - 1) * T
          = T⁻¹ * (T * Tᵀ * X) * T + T⁻¹ * (X⁻¹ * (Tᵀ⁻¹ * diagonal d * T⁻¹)) * T -
              T⁻¹ * 1 * T := by
                rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
      _ = (T⁻¹ * T) * (Tᵀ * X * T) +
            (T⁻¹ * X⁻¹ * Tᵀ⁻¹) * diagonal d * (T⁻¹ * T) - (T⁻¹ * T) := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Tᵀ * X * T + T⁻¹ * X⁻¹ * Tᵀ⁻¹ * diagonal d - 1 := by
              rw [hT_inv_mul, Matrix.one_mul, Matrix.mul_one]
  have hloss_B : loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 := by
    unfold loss
    rw [hres_eq B hB_pd]
    have hYB : Tᵀ * B * T = diagonal (best ∘ d) := by
      calc
        Tᵀ * B * T = (Tᵀ * Tᵀ⁻¹) * diagonal (best ∘ d) * (T⁻¹ * T) := by
          simp only [B, Matrix.mul_assoc]
        _ = diagonal (best ∘ d) := by rw [hTt_mul_inv, hT_inv_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hYB]
    have hdiag_inv : (diagonal (best ∘ d))⁻¹ = diagonal (fun i => (best (d i))⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [mul_inv_cancel₀ (best_pos (hd_pos i)).ne']
      · simp [hij]
    rw [hdiag_inv, Matrix.diagonal_mul_diagonal]
    have hE_eq : diagonal (best ∘ d) + diagonal (fun i => (best (d i))⁻¹ * d i) - 1 =
        diagonal (fun i => max 0 (2 * Real.sqrt (d i) - 1)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, Function.comp_apply]
        exact best_residual (hd_pos i)
      · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.one_apply_ne hij, add_zero, sub_zero]
    rw [hE_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]
    · intro j _ hji
      simp only [Matrix.diagonal_apply_ne _ hji.symm, sq, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  refine ⟨T, d, hT_unit, hA_eq, hC_diag, hd_pos, hB_pd, hloss_B, fun X hX => ?_⟩
  rw [hloss_B]
  unfold loss
  rw [hres_eq X hX]
  set Y : Matrix (Fin n) (Fin n) ℝ := Tᵀ * X * T
  have hY_pd : Y.PosDef := by
    have h1 : Tᴴ * X * T = Y := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← h1]
    exact hX.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hT_unit)
  have hdiag_drop : ∑ i : Fin n, ((Y + Y⁻¹ * diagonal d - 1) i i) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, ((Y + Y⁻¹ * diagonal d - 1) i j) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine le_trans ?_ hdiag_drop
  refine Finset.sum_le_sum fun i _ => ?_
  have hYii_pos : 0 < Y i i := by
    have hvec := hY_pd.2 (x := Finsupp.single i (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
    simpa [Finsupp.sum_single_index] using hvec
  have hcs : 1 ≤ Y i i * Y⁻¹ i i := posDef_diag_mul_inv_diag_ge_one hY_pd i
  have hYinv_ge : (Y i i)⁻¹ ≤ Y⁻¹ i i := by
    rw [inv_le_iff_one_le_mul₀ hYii_pos, mul_comm]
    exact hcs
  have hamgm : 2 * Real.sqrt (d i) ≤ Y i i + Y⁻¹ i i * d i := by
    have h1 : Y i i + (Y i i)⁻¹ * d i ≤ Y i i + Y⁻¹ i i * d i := by
      have := mul_le_mul_of_nonneg_right hYinv_ge (hd_pos i).le
      linarith
    have h2 : 2 * Real.sqrt (d i) ≤ Y i i + (Y i i)⁻¹ * d i := by
      have hsq : 0 ≤ (Y i i - Real.sqrt (d i)) ^ 2 := sq_nonneg _
      have hd_sq : Real.sqrt (d i) ^ 2 = d i := Real.sq_sqrt (hd_pos i).le
      have hmul : 2 * Real.sqrt (d i) * Y i i ≤ Y i i ^ 2 + d i := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul hYii_pos.le
      have hlhs : 2 * Real.sqrt (d i) * Y i i / Y i i = 2 * Real.sqrt (d i) :=
        mul_div_cancel_right₀ _ hYii_pos.ne'
      have hrhs : (Y i i ^ 2 + d i) / Y i i = Y i i + (Y i i)⁻¹ * d i := by
        field_simp [hYii_pos.ne']
      linarith
    linarith
  have hentry : (Y + Y⁻¹ * diagonal d - 1) i i = Y i i + Y⁻¹ i i * d i - 1 := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.one_apply_eq]
  rw [hentry]
  rcases le_or_gt (2 * Real.sqrt (d i) - 1) 0 with hle | hgt
  · rw [max_eq_left hle, zero_pow (by norm_num)]
    exact sq_nonneg _
  · rw [max_eq_right hgt.le]
    exact pow_le_pow_left₀ hgt.le (by linarith) 2

end OMA.P_mo_233082

theorem OMA.solution : type_of% @OMA.S_mo_233082.main := OMA.P_mo_233082.solution
