import OMAStatements.S_mo_121477

open OMA.S_mo_121477 Matrix MeasureTheory
open scoped Matrix MatrixOrder

private theorem congruence_form
    (A H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((Aᵀ * H * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem scale_form
    (H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (r : ℝ) :
    (r • x) ⬝ᵥ (H *ᵥ (r • x)) = r^2 * (x ⬝ᵥ (H *ᵥ x)) := by
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  constructor
  · intro A
    let K := Aᵀ * H * A
    have hK : K.IsHermitian := by
      have hk := (hH.posSemidef.conjTranspose_mul_mul_same A).1
      simpa only [conjTranspose_eq_transpose_of_trivial] using hk
    have hform (x : Fin 2 → ℝ) :
        star x ⬝ᵥ ((1 - K) *ᵥ x) = (x ⬝ᵥ x) - ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x))) := by
      simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub]
      rw [congruence_form]
    constructor
    · intro h
      apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub hK)
      intro x
      rw [hform, sub_nonneg]
      by_cases hx : x = 0
      · simp [hx]
      let q := x ⬝ᵥ x
      have hq : 0 < q := by
        simpa only [q, star_trivial] using dotProduct_self_star_pos_iff.mpr hx
      let r := (Real.sqrt q)⁻¹
      have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hq)
      have hrq : r^2 * q = 1 := by
        dsimp [r]
        rw [inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
      have hball : r • x ∈ ellipse 1 := by
        change (r • x) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (r • x)) ≤ 1
        rw [scale_form, one_mulVec]
        exact hrq.le
      have hy := h (Set.mem_image_of_mem A.mulVec hball)
      change (A *ᵥ (r • x)) ⬝ᵥ (H *ᵥ (A *ᵥ (r • x))) ≤ 1 at hy
      rw [mulVec_smul, scale_form, ← hrq] at hy
      exact le_of_mul_le_mul_left hy (sq_pos_of_pos hr)
    · intro h
      rintro _ ⟨x, hx, rfl⟩
      have hle := h.dotProduct_mulVec_nonneg x
      rw [hform, sub_nonneg] at hle
      change x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ≤ 1 at hx
      rw [one_mulVec] at hx
      exact hle.trans hx
  · let R := CFC.sqrt H
    have hR : R.PosSemidef := (CFC.sqrt_nonneg H).posSemidef
    have hRT : Rᵀ = R := by
      simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR.1
    have hRR : R * R = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
    have hRdet : R.det ≠ 0 := by
      have h := congrArg Matrix.det hRR
      rw [Matrix.det_mul] at h
      intro hz
      rw [hz, zero_mul] at h
      exact hH.det_pos.ne' h.symm
    have hrs : |R.det| = Real.sqrt H.det := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      simpa only [pow_two, Matrix.det_mul] using congrArg Matrix.det hRR
    have hset : ellipse H = R.mulVec ⁻¹' ellipse 1 := by
      ext x
      change x ⬝ᵥ (H *ᵥ x) ≤ 1 ↔ (R *ᵥ x) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (R *ᵥ x)) ≤ 1
      rw [one_mulVec]
      have hh := congruence_form R (1 : Matrix (Fin 2) (Fin 2) ℝ) x
      rw [mul_one, hRT, hRR, one_mulVec] at hh
      rw [hh]
    have hm (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous A.mulVec := by
      fun_prop
    have hmeas : MeasurableSet (ellipse 1) := by
      apply IsClosed.measurableSet
      apply isClosed_le ?_ continuous_const
      simp only [one_mulVec, dotProduct]
      fun_prop
    rw [hset, ← Measure.map_apply (hm R).measurable hmeas]
    change Measure.map (Matrix.toLin' R) volume (ellipse 1) = _
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hRdet, Measure.smul_apply, smul_eq_mul,
      abs_inv, hrs]
