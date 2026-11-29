import OMAStatements.S_mo_165452

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace OMA.S_mo_165452.Proof

private lemma opNorm_le_of_quad_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin n),
      |⟪x, Matrix.toEuclideanLin A x⟫| ≤ M * ‖x‖ ^ 2) :
    ‖A‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_iff hM |>.mpr fun x => ?_
  set f := Matrix.toEuclideanLin A
  change ‖f x‖ ≤ M * ‖x‖
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, f v⟫ = ⟪v, f u⟫ := by
    intro u v
    have hH := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have h1 : ⟪f u, v⟫ = ⟪u, f v⟫ := hH u v
    rw [real_inner_comm v (f u)] at h1
    exact h1.symm
  by_cases hfx : f x = 0
  · rw [hfx, norm_zero]
    exact mul_nonneg hM (norm_nonneg x)
  · have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 => hfx (by rw [hx0, map_zero])
    let y : EuclideanSpace ℝ (Fin n) := (‖x‖ / ‖f x‖) • f x
    have hy_norm : ‖y‖ = ‖x‖ := by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hx_pos hfx_pos)]
      field_simp [ne_of_gt hfx_pos]
    have hy_inner : ⟪y, f x⟫ = ‖x‖ * ‖f x‖ := by
      simp only [y, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hfx_pos]
    have hpol : ⟪x + y, f (x + y)⟫ - ⟪x - y, f (x - y)⟫ = 4 * ⟪y, f x⟫ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      have hxy : ⟪x, f y⟫ = ⟪y, f x⟫ := hsymm x y
      linarith
    have h1 : ⟪x + y, f (x + y)⟫ ≤ M * ‖x + y‖ ^ 2 := (le_abs_self _).trans (hquad (x + y))
    have h2 : -(M * ‖x - y‖ ^ 2) ≤ ⟪x - y, f (x - y)⟫ := by
      have := (neg_abs_le ⟪x - y, f (x - y)⟫)
      linarith [hquad (x - y)]
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ x y
      nlinarith
    have h4 : 4 * (‖x‖ * ‖f x‖) ≤ 4 * (M * ‖x‖ ^ 2) := by
      calc 4 * (‖x‖ * ‖f x‖)
          = ⟪x + y, f (x + y)⟫ - ⟪x - y, f (x - y)⟫ := by rw [← hy_inner, ← hpol]
        _ ≤ M * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by linarith
        _ = M * (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := by rw [hpar]
        _ = 4 * (M * ‖x‖ ^ 2) := by rw [hy_norm]; ring
    nlinarith

private lemma inner_toEuclideanLin_eq_dot {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (v : EuclideanSpace ℝ (Fin q)) :
    ⟪u, Matrix.toEuclideanLin M v⟫ = dotProduct u.ofLp (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [dotProduct_comm]

private lemma dotProduct_transpose_mulVec {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (u : Fin q → ℝ) (v : Fin p → ℝ) :
    dotProduct u (Aᵀ *ᵥ v) = dotProduct (A *ᵥ u) v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma norm_toEuclideanLin_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) v

private lemma main_proof :
    ∀ n m : ℕ, m < n →
      ∀ (S : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin m) ℝ)
        (F : Matrix (Fin m) (Fin m) ℝ),
      ‖S‖ ≤ 1 → Pᵀ * P = 1 → F.IsHermitian → ‖F‖ < 1 →
      let E := Sᵀ * (1 - P * Pᵀ) * S
      let T := Sᵀ * (1 - P * (1 - F) * Pᵀ) * S
      ‖E‖ < 1 → ‖T‖ ≤ ‖E‖ + ‖F‖ * (1 - ‖E‖) ∧ ‖T‖ < 1 := by
  intro n m _ S P F hS hP hF_herm hF_lt E T hE_lt
  have hE_nonneg : 0 ≤ ‖E‖ := norm_nonneg E
  have hF_nonneg : 0 ≤ ‖F‖ := norm_nonneg F
  have hM_nonneg : 0 ≤ ‖E‖ + ‖F‖ * (1 - ‖E‖) := by nlinarith
  have hM_lt : ‖E‖ + ‖F‖ * (1 - ‖E‖) < 1 := by nlinarith
  have hT_herm : T.IsHermitian := by
    show Tᴴ = T
    have hF_t : Fᵀ = F := by
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hF_herm
    simp only [T, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose, hF_t, Matrix.mul_assoc]
  have hT_bound : ‖T‖ ≤ ‖E‖ + ‖F‖ * (1 - ‖E‖) := by
    refine opNorm_le_of_quad_le T hT_herm hM_nonneg fun x => ?_
    set y : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin S x
    set z : EuclideanSpace ℝ (Fin m) := Matrix.toEuclideanLin Pᵀ y
    have hy_ofLp : y.ofLp = S *ᵥ x.ofLp := rfl
    have hz_ofLp : z.ofLp = Pᵀ *ᵥ (S *ᵥ x.ofLp) := rfl
    have hy_norm : ‖y‖ ≤ ‖x‖ := by
      calc ‖y‖ ≤ ‖S‖ * ‖x‖ := norm_toEuclideanLin_le S x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    have hEx_mid : dotProduct x.ofLp (E *ᵥ x.ofLp) =
        dotProduct (S *ᵥ x.ofLp) ((1 - P * Pᵀ) *ᵥ (S *ᵥ x.ofLp)) := by
      dsimp only [E]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_transpose_mulVec]
    have hEx : ⟪x, Matrix.toEuclideanLin E x⟫ = ‖y‖ ^ 2 - ‖z‖ ^ 2 := by
      rw [inner_toEuclideanLin_eq_dot, hEx_mid]
      have h2 : dotProduct (S *ᵥ x.ofLp) ((1 - P * Pᵀ) *ᵥ (S *ᵥ x.ofLp)) =
          dotProduct (S *ᵥ x.ofLp) (S *ᵥ x.ofLp) -
          dotProduct (Pᵀ *ᵥ (S *ᵥ x.ofLp)) (Pᵀ *ᵥ (S *ᵥ x.ofLp)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
        congr 1
        have hpt : P = Pᵀᵀ := (Matrix.transpose_transpose P).symm
        conv_lhs => rw [hpt]
        exact dotProduct_transpose_mulVec Pᵀ (S *ᵥ x.ofLp) (Pᵀ *ᵥ (S *ᵥ x.ofLp))
      have hyn : dotProduct (S *ᵥ x.ofLp) (S *ᵥ x.ofLp) = ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, hy_ofLp]
        simp
      have hzn : dotProduct (Pᵀ *ᵥ (S *ᵥ x.ofLp)) (Pᵀ *ᵥ (S *ᵥ x.ofLp)) = ‖z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, hz_ofLp]
        simp
      rw [h2, hyn, hzn]
    have hEx_nonneg : 0 ≤ ⟪x, Matrix.toEuclideanLin E x⟫ := by
      rw [inner_toEuclideanLin_eq_dot, hEx_mid]
      have hidem : (1 - P * Pᵀ) * (1 - P * Pᵀ) = 1 - P * Pᵀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul]
        have hpp : (P * Pᵀ) * (P * Pᵀ) = P * Pᵀ := by
          calc (P * Pᵀ) * (P * Pᵀ) = P * (Pᵀ * P) * Pᵀ := by simp only [Matrix.mul_assoc]
            _ = P * Pᵀ := by rw [hP, Matrix.mul_one]
        rw [hpp]
        abel
      have hsym : (1 - P * Pᵀ)ᵀ = 1 - P * Pᵀ := by
        simp [Matrix.transpose_sub, Matrix.transpose_mul]
      have h1 : dotProduct (S *ᵥ x.ofLp) ((1 - P * Pᵀ) *ᵥ (S *ᵥ x.ofLp)) =
          dotProduct ((1 - P * Pᵀ) *ᵥ (S *ᵥ x.ofLp)) ((1 - P * Pᵀ) *ᵥ (S *ᵥ x.ofLp)) := by
        conv_lhs => rw [← hidem, ← Matrix.mulVec_mulVec, ← hsym]
        rw [dotProduct_transpose_mulVec, hsym]
      rw [h1]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hEx_le : ⟪x, Matrix.toEuclideanLin E x⟫ ≤ ‖E‖ * ‖x‖ ^ 2 := by
      calc ⟪x, Matrix.toEuclideanLin E x⟫
          ≤ ‖x‖ * ‖Matrix.toEuclideanLin E x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖E‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le E x) (norm_nonneg x)
        _ = ‖E‖ * ‖x‖ ^ 2 := by ring
    have hTx : ⟪x, Matrix.toEuclideanLin T x⟫ =
        ⟪x, Matrix.toEuclideanLin E x⟫ + ⟪z, Matrix.toEuclideanLin F z⟫ := by
      have hTE : T = E + Sᵀ * (P * (F * (Pᵀ * S))) := by
        dsimp only [T, E]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      rw [hTE, inner_toEuclideanLin_eq_dot, Matrix.add_mulVec, dotProduct_add,
          ← inner_toEuclideanLin_eq_dot E x x]
      congr 1
      rw [inner_toEuclideanLin_eq_dot, hz_ofLp]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      rw [dotProduct_transpose_mulVec]
      have hpt : P = Pᵀᵀ := (Matrix.transpose_transpose P).symm
      conv_lhs => rw [hpt]
      rw [dotProduct_transpose_mulVec, Matrix.transpose_transpose]
    have hz_bound : |⟪z, Matrix.toEuclideanLin F z⟫| ≤ ‖F‖ * ‖z‖ ^ 2 := by
      calc |⟪z, Matrix.toEuclideanLin F z⟫|
          ≤ ‖z‖ * ‖Matrix.toEuclideanLin F z‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z‖ * (‖F‖ * ‖z‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le F z) (norm_nonneg z)
        _ = ‖F‖ * ‖z‖ ^ 2 := by ring
    have hz_sq : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 - ⟪x, Matrix.toEuclideanLin E x⟫ := by
      have hysq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg x]
      linarith
    have hFz_le : |⟪z, Matrix.toEuclideanLin F z⟫| ≤
        ‖F‖ * (‖x‖ ^ 2 - ⟪x, Matrix.toEuclideanLin E x⟫) :=
      le_trans hz_bound (mul_le_mul_of_nonneg_left hz_sq hF_nonneg)
    rw [hTx, abs_le]
    have h1 := (abs_le.mp hFz_le).1
    have h2 := (abs_le.mp hFz_le).2
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · nlinarith [sq_nonneg ‖x‖]
  exact ⟨hT_bound, lt_of_le_of_lt hT_bound hM_lt⟩

end OMA.S_mo_165452.Proof

theorem OMA.solution : type_of% @OMA.S_mo_165452.main :=
  OMA.S_mo_165452.Proof.main_proof
