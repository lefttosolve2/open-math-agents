import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let φ₁ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lmul' ℝ
  let φ₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ).toAlgHom
  have hp₁ : (RingHom.ker φ₁.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hp₂ : (RingHom.ker φ₂.toRingHom).IsPrime := RingHom.ker_isPrime _
  let p₁ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₁.toRingHom, hp₁⟩
  let p₂ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₂.toRingHom, hp₂⟩
  have h : p₁ = p₂ := hinj (Subsingleton.elim _ _)
  have hI : RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom :=
    congrArg PrimeSpectrum.asIdeal h
  have ht₁ : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I : ℂ ⊗[ℝ] ℂ) ∈
      RingHom.ker φ₁.toRingHom := by
    rw [RingHom.mem_ker]
    change φ₁ (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) = 0
    rw [map_sub]
    simp [φ₁]
  rw [hI, RingHom.mem_ker] at ht₁
  change φ₂ (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) = 0 at ht₁
  rw [map_sub] at ht₁
  simp only [φ₂, Algebra.TensorProduct.productMap_apply_tmul] at ht₁
  simp [Complex.ext_iff] at ht₁
