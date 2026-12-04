import OMAStatements.S_mo_121477

namespace OMA.P_mo_121477

open OMA.S_mo_121477 Matrix MeasureTheory
open scoped Matrix

theorem solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  have hH_symm : H.IsHermitian := hH.isHermitian
  have hH_trans : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH_symm
  constructor
  · intro A
    have hM_symm : (1 - Aᵀ * H * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, hH_trans, Matrix.mul_assoc]
    have hquad_id : ∀ x : Fin 2 → ℝ,
        star x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) = x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
      intro x
      simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub]
      congr 1
      calc x ⬝ᵥ ((Aᵀ * H * A) *ᵥ x)
          = x ⬝ᵥ (Aᵀ *ᵥ (H *ᵥ (A *ᵥ x))) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (x ᵥ* Aᵀ) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := Matrix.dotProduct_mulVec x Aᵀ _
        _ = (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by rw [Matrix.vecMul_transpose]
    constructor
    · intro hsub
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hM_symm, fun x => ?_⟩
      rw [hquad_id x]
      by_cases hx : x = 0
      · subst hx; simp
      · have hx_pos : 0 < x ⬝ᵥ x := by
          have h1 : x ⬝ᵥ x = ∑ i : Fin 2, x i ^ 2 := by
            simp [dotProduct, sq]
          rw [h1]
          have hne : ∃ i : Fin 2, x i ≠ 0 := by
            by_contra hall; push Not at hall; exact hx (funext hall)
          obtain ⟨i, hi⟩ := hne
          exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
        let t : ℝ := Real.sqrt (x ⬝ᵥ x)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr hx_pos
        let u : Fin 2 → ℝ := t⁻¹ • x
        have hu_mem : u ∈ ellipse 1 := by
          change u ⬝ᵥ (1 *ᵥ u) ≤ 1
          rw [one_mulVec]
          have hdot : u ⬝ᵥ u = (t⁻¹) ^ 2 * (x ⬝ᵥ x) := by
            simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
          rw [hdot, inv_pow, Real.sq_sqrt hx_pos.le, inv_mul_cancel₀ hx_pos.ne']
        have hAu : A *ᵥ u ∈ ellipse H := hsub ⟨u, hu_mem, rfl⟩
        change (A *ᵥ u) ⬝ᵥ (H *ᵥ (A *ᵥ u)) ≤ 1 at hAu
        have hscale : (A *ᵥ u) ⬝ᵥ (H *ᵥ (A *ᵥ u)) =
            (t⁻¹) ^ 2 * ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x))) := by
          simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        rw [hscale, inv_pow, Real.sq_sqrt hx_pos.le] at hAu
        have hle : (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ x := by
          have := mul_le_mul_of_nonneg_left hAu hx_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul, mul_one] at this
        linarith
    · intro hpsd
      rintro y ⟨x, hx, rfl⟩
      change x ⬝ᵥ (1 *ᵥ x) ≤ 1 at hx
      rw [one_mulVec] at hx
      have h0 : 0 ≤ star x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
      rw [hquad_id x] at h0
      change (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ 1
      linarith
  · -- Area formula via spectral square root S of H: Sᵀ * S = H, S.det = √(H.det)!
    let eig := hH_symm.eigenvalues
    have heig_pos : ∀ i : Fin 2, 0 < eig i := fun i => hH.eigenvalues_pos i
    let U : Matrix (Fin 2) (Fin 2) ℝ := (hH_symm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
    have hU_orth1 : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hH_symm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hU_orth2 : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH_symm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hH_spec : H = U * Matrix.diagonal eig * Uᵀ := by
      have h := hH_symm.spectral_theorem
      simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using h
    let S : Matrix (Fin 2) (Fin 2) ℝ := U * Matrix.diagonal (fun i => Real.sqrt (eig i)) * Uᵀ
    have hS_trans : Sᵀ = S := by
      simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
    have hS_sq : Sᵀ * S = H := by
      rw [hS_trans]
      calc S * S
          = U * Matrix.diagonal (fun i => Real.sqrt (eig i)) * (Uᵀ * U) *
              Matrix.diagonal (fun i => Real.sqrt (eig i)) * Uᵀ := by
              simp only [S, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => Real.sqrt (eig i)) *
              Matrix.diagonal (fun i => Real.sqrt (eig i))) * Uᵀ := by
              rw [hU_orth2, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal eig * Uᵀ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              congr 1
              ext i
              exact Real.mul_self_sqrt (heig_pos i).le
        _ = H := hH_spec.symm
    have hS_det_pos : 0 < S.det := by
      have hU_det : U.det * U.det = 1 := by
        have h := congrArg Matrix.det hU_orth1
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        exact h
      calc S.det = U.det * (Matrix.diagonal (fun i => Real.sqrt (eig i))).det * Uᵀ.det := by
            simp [S, Matrix.det_mul]
        _ = (U.det * U.det) * ∏ i : Fin 2, Real.sqrt (eig i) := by
            rw [Matrix.det_transpose, Matrix.det_diagonal]; ring
        _ = ∏ i : Fin 2, Real.sqrt (eig i) := by rw [hU_det, one_mul]
        _ > 0 := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (heig_pos i)
    have hS_det_sq : S.det ^ 2 = H.det := by
      calc S.det ^ 2 = Sᵀ.det * S.det := by rw [Matrix.det_transpose, sq]
        _ = (Sᵀ * S).det := (Matrix.det_mul Sᵀ S).symm
        _ = H.det := by rw [hS_sq]
    have hS_det_eq : S.det = Real.sqrt H.det := by
      rw [← hS_det_sq, Real.sqrt_sq hS_det_pos.le]
    have hellipse_pre : ellipse H = (Matrix.toLin' S) ⁻¹' ellipse 1 := by
      ext x
      simp only [ellipse, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply, one_mulVec]
      have h1 : (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (H *ᵥ x) := by
        calc (S *ᵥ x) ⬝ᵥ (S *ᵥ x)
            = (x ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ x) := by rw [Matrix.vecMul_transpose]
          _ = x ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ x)) := (Matrix.dotProduct_mulVec x Sᵀ (S *ᵥ x)).symm
          _ = x ⬝ᵥ ((Sᵀ * S) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = x ⬝ᵥ (H *ᵥ x) := by rw [hS_sq]
      rw [h1]
    rw [hellipse_pre]
    have hlin_det : (Matrix.toLin' S).det = S.det := LinearMap.det_toLin' S
    rw [Measure.addHaar_preimage_linearMap volume (by rw [hlin_det]; exact hS_det_pos.ne') (ellipse 1),
      hlin_det, hS_det_eq, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

end OMA.P_mo_121477

theorem OMA.solution : type_of% @OMA.S_mo_121477.main :=
  OMA.P_mo_121477.solution
