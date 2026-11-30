import OMAStatements.S_mo_260997

open scoped Kronecker Matrix
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  classical
  let R (g : G) := (ρ g ⊗ₖ τ g) ⊗ₖ υ g
  let c := (Fintype.card G : ℂ)⁻¹
  let P := c • ∑ g, R g
  have hR (g h : G) : R (g * h) = R g * R h := by
    simp only [R, map_mul, mul_kronecker_mul]
  have hP (g : G) : R g * P = P := by
    rw [show P = c • ∑ g, R g from rfl, Matrix.mul_smul, Finset.mul_sum]
    simp only [← hR]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft g) R
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [mulVec_mulVec, hP]
    · intro hv
      refine ⟨v, ?_⟩
      change (c • ∑ g, R g) *ᵥ v = v
      change ∀ g, R g *ᵥ v = v at hv
      rw [smul_mulVec, sum_mulVec]
      simp only [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        c, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · change (c • ∑ g, R g) * P = P
    rw [smul_mul, Finset.sum_mul]
    simp only [hP, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      c, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro h k
    change _ = ((c • ∑ g, R g) * ((1 ⊗ₖ τ h) ⊗ₖ υ k)).trace
    rw [smul_mul, trace_smul, Finset.sum_mul, trace_sum]
    simp only [R, ← mul_kronecker_mul, mul_one, ← map_mul, trace_kronecker, smul_eq_mul, c]
