import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  obtain ⟨M, hM⟩ : ∃ M : G → Matrix ((I × J) × K) ((I × J) × K) ℂ,
      ∀ g, M g = (ρ g ⊗ₖ τ g) ⊗ₖ υ g := ⟨_, fun _ => rfl⟩
  have hmul : ∀ g h, M (g * h) = M g * M h := by
    intro g h
    simp only [hM, map_mul, Matrix.mul_kronecker_mul]
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨P, hP⟩ : ∃ P : Matrix ((I × J) × K) ((I × J) × K) ℂ,
      P = (Fintype.card G : ℂ)⁻¹ • ∑ g, M g := ⟨_, rfl⟩
  have hMP : ∀ h, M h * P = P := by
    intro h
    rw [hP, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    simp only [← hmul]
    exact Equiv.sum_comp (Equiv.mulLeft h) M
  have hPP : P * P = P := by
    nth_rw 1 [hP]
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp only [hMP, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨P, ?_, hPP, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [← hM g, Matrix.mulVec_mulVec, hMP]
    · intro hv
      simp only [← hM] at hv
      refine ⟨v, ?_⟩
      rw [hP, Matrix.smul_mulVec, Matrix.sum_mulVec]
      simp only [hv, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro h k
    rw [hP, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hM g, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
      Matrix.trace_kronecker, Matrix.trace_kronecker, map_mul, map_mul]
