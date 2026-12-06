import OMAStatements.S_mo_121477
import Mathlib

open Matrix MeasureTheory
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  have hH_symm : Hᵀ = H := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  constructor
  · intro A
    have hM_herm : (1 - Aᵀ * H * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hH_symm, Matrix.mul_assoc]
    have hquad : ∀ x : Fin 2 → ℝ,
        star x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) = x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
      intro x
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      congr 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    constructor
    · intro hsub
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hM_herm, fun x => ?_⟩
      rw [hquad x, sub_nonneg]
      by_cases hx : x = 0
      · simp [hx]
      · have hx_pos : 0 < x ⬝ᵥ x := by
          have hne : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
          obtain ⟨i, hi⟩ := hne
          have hsum : x ⬝ᵥ x = ∑ j : Fin 2, x j ^ 2 := by
            simp only [dotProduct, sq]
          rw [hsum]
          exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
        set r : ℝ := Real.sqrt (x ⬝ᵥ x)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hx_pos
        set u : Fin 2 → ℝ := r⁻¹ • x
        have hu : u ∈ OMA.S_mo_121477.ellipse 1 := by
          change u ⬝ᵥ (1 *ᵥ u) ≤ 1
          rw [Matrix.one_mulVec]
          dsimp only [u]
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
          have hr2 : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hx_pos.le
          have h1 : r⁻¹ * r⁻¹ * (r * r) = 1 := by field_simp [hr_pos.ne']
          rw [← hr2, h1]
        have hAu : A *ᵥ u ∈ OMA.S_mo_121477.ellipse H := hsub ⟨u, hu, rfl⟩
        change (A *ᵥ u) ⬝ᵥ (H *ᵥ (A *ᵥ u)) ≤ 1 at hAu
        have hscale : (A *ᵥ u) ⬝ᵥ (H *ᵥ (A *ᵥ u)) =
            (r * r)⁻¹ * ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x))) := by
          dsimp only [u]
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul]
          ring
        rw [hscale, Real.mul_self_sqrt hx_pos.le] at hAu
        have hmul := mul_le_mul_of_nonneg_left hAu hx_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul, mul_one] at hmul
        exact hmul
    · intro hpsd
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
      rintro _ ⟨x, hx, rfl⟩
      change x ⬝ᵥ (1 *ᵥ x) ≤ 1 at hx
      rw [Matrix.one_mulVec] at hx
      change (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ 1
      have h0 : 0 ≤ star x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) := hpsd.2 x
      rw [hquad x] at h0
      linarith
  · let U : Matrix (Fin 2) (Fin 2) ℝ := hH.isHermitian.eigenvectorUnitary
    let d : Fin 2 → ℝ := hH.isHermitian.eigenvalues
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i => Real.sqrt (d i)) * star U
    have hSTS : Sᵀ * S = H := by
      have hST : Sᵀ = U * diagonal (fun i => Real.sqrt (d i)) := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        dsimp only [S]
        change star (diagonal (fun i => Real.sqrt (d i)) * star U) = _
        rw [star_mul, star_star]
        congr 1
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        rfl
      rw [hST]
      dsimp only [S]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal]
      have hdiag : (fun i => Real.sqrt (d i) * Real.sqrt (d i)) = d := by
        ext i
        exact Real.mul_self_sqrt (hH.eigenvalues_pos i).le
      rw [hdiag, ← Matrix.mul_assoc]
      simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def] using
        hH.isHermitian.spectral_theorem.symm
    have hpre : OMA.S_mo_121477.ellipse H = S.toLin' ⁻¹' OMA.S_mo_121477.ellipse 1 := by
      ext x
      simp only [Set.mem_preimage, OMA.S_mo_121477.ellipse, Set.mem_ofPred_eq, Matrix.toLin'_apply,
        Matrix.one_mulVec]
      have heq : x ⬝ᵥ (H *ᵥ x) = (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
        rw [← hSTS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [heq]
    have hdet_sq : S.det ^ 2 = H.det := by
      calc S.det ^ 2 = Sᵀ.det * S.det := by rw [sq, Matrix.det_transpose]
        _ = (Sᵀ * S).det := (Matrix.det_mul _ _).symm
        _ = H.det := by rw [hSTS]
    have hdet_pos : 0 < H.det := hH.det_pos
    have hSdet_ne : LinearMap.det S.toLin' ≠ 0 := by
      rw [LinearMap.det_toLin']
      intro h0
      rw [h0, zero_pow (by norm_num)] at hdet_sq
      linarith
    have hSdet_abs : |S.det| = Real.sqrt H.det := by
      rw [← hdet_sq, Real.sqrt_sq_eq_abs]
    rw [hpre, Measure.addHaar_preimage_linearMap volume hSdet_ne, LinearMap.det_toLin',
      abs_inv, hSdet_abs]
