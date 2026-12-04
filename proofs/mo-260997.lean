import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  obtain ⟨T, hTdef⟩ : ∃ T : G → Matrix ((I × J) × K) ((I × J) × K) ℂ,
      ∀ g, T g = (ρ g ⊗ₖ τ g) ⊗ₖ υ g := ⟨_, fun _ => rfl⟩
  have hT : ∀ g h, T g * T h = T (g * h) := by
    intro g h
    simp only [hTdef, Matrix.mul_kronecker_mul, map_mul]
  have hc : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = (Fintype.card G : ℂ)⁻¹ := ⟨_, rfl⟩
  have hcard : c * (Fintype.card G : ℂ) = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hc
  obtain ⟨P, hPdef⟩ : ∃ P, P = c • ∑ g, T g := ⟨_, rfl⟩
  have hPT : ∀ h, P * T h = P := by
    intro h
    rw [hPdef, Matrix.smul_mul, Finset.sum_mul]
    simp_rw [hT]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)
  have hTP : ∀ h, T h * P = P := by
    intro h
    rw [hPdef, Matrix.mul_smul, Finset.mul_sum]
    simp_rw [hT]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [← hTdef, Matrix.mulVec_mulVec, hTP]
    · intro hv
      have hv' : ∀ g, T g *ᵥ v = v := fun g => by rw [hTdef]; exact hv g
      refine ⟨v, ?_⟩
      rw [hPdef, Matrix.smul_mulVec, Matrix.sum_mulVec]
      simp_rw [hv']
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcard, one_smul]
  · calc P * P = P * (c • ∑ g, T g) := by rw [← hPdef]
      _ = c • ∑ g, P * T g := by rw [Matrix.mul_smul, Finset.mul_sum]
      _ = P := by
        simp_rw [hPT]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcard, one_smul]
  · intro h k
    rw [hPdef, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hcdef]
    congr 1
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [hTdef, map_mul, map_mul]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
      Matrix.trace_kronecker]
