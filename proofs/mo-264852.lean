import OMAStatements.S_mo_264852

open OMA.S_mo_264852
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  intro n m A B C hA hC hCd
  have hCi : C⁻¹.PosSemidef := hC.inv
  have hS : ∀ z : Fin n → ℝ, (A + B * C⁻¹ * Bᵀ) *ᵥ z
      = A *ᵥ z + B *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ z)) := by
    intro z
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  constructor
  · intro hinj x hAx hBx
    apply hinj
    rw [hS, hAx, hBx, mulVec_zero, mulVec_zero, add_zero, mulVec_zero]
  · intro h x y hxy
    have key : ∀ z : Fin n → ℝ, (A + B * C⁻¹ * Bᵀ) *ᵥ z = 0 → z = 0 := by
      intro z hz
      have h0 : z ⬝ᵥ (A *ᵥ z) + (Bᵀ *ᵥ z) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ z)) = 0 := by
        have := congrArg (fun v => z ⬝ᵥ v) hz
        simp only [hS, dotProduct_add, dotProduct_zero] at this
        have e : z ⬝ᵥ (B *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ z))) = (Bᵀ *ᵥ z) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ z)) := by
          rw [dotProduct_mulVec, mulVec_transpose]
        rw [e] at this
        exact this
      have n1 : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
        simpa using hA.dotProduct_mulVec_nonneg z
      have n2 : 0 ≤ (Bᵀ *ᵥ z) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ z)) := by
        simpa using hCi.dotProduct_mulVec_nonneg (Bᵀ *ᵥ z)
      have e1 : z ⬝ᵥ (A *ᵥ z) = 0 := by linarith
      have e2 : (Bᵀ *ᵥ z) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ z)) = 0 := by linarith
      have hAz : A *ᵥ z = 0 := by
        have := (hA.dotProduct_mulVec_zero_iff z).1 (by simpa using e1)
        exact this
      have hBz : Bᵀ *ᵥ z = 0 := by
        have := (hCi.dotProduct_mulVec_zero_iff (Bᵀ *ᵥ z)).1 (by simpa using e2)
        have hc : C *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ z)) = Bᵀ *ᵥ z := by
          rw [mulVec_mulVec, mul_nonsing_inv C hCd, one_mulVec]
        rw [← hc, this, mulVec_zero]
      exact h z hAz hBz
    have : (A + B * C⁻¹ * Bᵀ) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (key _ this)
