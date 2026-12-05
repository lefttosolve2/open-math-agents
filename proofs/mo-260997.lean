import OMAStatements.S_mo_260997
import Mathlib

/-!
Let M g be the triple Kronecker product of the three representations and P the average of M g
over the group. M is multiplicative, so M h * P = P for every h, which gives P * P = P, the
description of the range of P as the invariant vectors, and the trace formula via
the mixed product property and the multiplicativity of the trace of Kronecker products.
-/

open scoped Kronecker Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  obtain ⟨M, hMdef⟩ : ∃ M : G → Matrix ((I × J) × K) ((I × J) × K) ℂ,
      M = fun g => (ρ g ⊗ₖ τ g) ⊗ₖ υ g := ⟨_, rfl⟩
  have hMg : ∀ g, M g = (ρ g ⊗ₖ τ g) ⊗ₖ υ g := fun g => by rw [hMdef]
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hM : ∀ g h, M (g * h) = M g * M h := by
    intro g h
    rw [hMg, hMg, hMg, map_mul, map_mul, map_mul, Matrix.mul_kronecker_mul,
      Matrix.mul_kronecker_mul]
  have hS : ∀ h, M h * ∑ g, M g = ∑ g, M g := by
    intro h
    rw [Finset.mul_sum]
    calc ∑ g, M h * M g = ∑ g, M (h * g) := Finset.sum_congr rfl (fun g _ => (hM h g).symm)
      _ = ∑ g, M g := Equiv.sum_comp (Equiv.mulLeft h) M
  have hSS : (∑ g, M g) * ∑ g, M g = Fintype.card G • ∑ g, M g := by
    rw [Finset.sum_mul]
    simp only [hS, Finset.sum_const, Finset.card_univ]
  have hMP : ∀ h, M h * ((Fintype.card G : ℂ)⁻¹ • ∑ g, M g) =
      (Fintype.card G : ℂ)⁻¹ • ∑ g, M g := by
    intro h
    rw [Matrix.mul_smul, hS]
  refine ⟨(Fintype.card G : ℂ)⁻¹ • ∑ g, M g, ?_, ?_, ?_⟩
  · intro v
    simp only [← hMg]
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [Matrix.mulVec_mulVec, hMP]
    · intro hv
      refine ⟨v, ?_⟩
      rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
      simp only [hv, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hSS, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul (Fintype.card G : ℂ)⁻¹ (Fintype.card G : ℂ), inv_mul_cancel₀ hc, one_smul]
  · intro h k
    rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [hMg, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← map_mul τ, ← map_mul υ, Matrix.trace_kronecker, Matrix.trace_kronecker]
