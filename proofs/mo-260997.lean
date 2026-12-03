import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  set R : G → Matrix ((I × J) × K) ((I × J) × K) ℂ := fun g => (ρ g ⊗ₖ τ g) ⊗ₖ υ g with hRdef
  have hR : ∀ g h, R g * R h = R (g * h) := by
    intro g h
    simp only [hRdef, map_mul, Matrix.mul_kronecker_mul]
  have hR1 : R 1 = 1 := by
    simp only [hRdef, map_one, Matrix.one_kronecker_one]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set c : ℂ := (Fintype.card G : ℂ)⁻¹ with hc
  set P : Matrix ((I × J) × K) ((I × J) × K) ℂ := c • ∑ g, R g with hP
  have hRP : ∀ g, R g * P = P := by
    intro g
    rw [hP, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    simp only [hR]
    exact Equiv.sum_comp (Equiv.mulLeft g) R
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [Matrix.mulVec_mulVec, hRP]
    · intro hv
      refine ⟨v, ?_⟩
      rw [hP, Matrix.smul_mulVec, Matrix.sum_mulVec]
      rw [Finset.sum_congr rfl (fun g _ => hv g), Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, inv_mul_cancel₀ hcard, one_smul]
  · nth_rewrite 1 [hP]
    rw [Matrix.smul_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun g _ => hRP g), Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, inv_mul_cancel₀ hcard, one_smul]
  · intro h k
    rw [hP, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [hRdef, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, mul_one, map_mul]
