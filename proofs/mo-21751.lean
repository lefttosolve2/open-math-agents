import OMAStatements.S_mo_21751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let φ1 : TensorProduct ℝ ℂ ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
  let φ2 : TensorProduct ℝ ℂ ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
  let P1 : PrimeSpectrum (TensorProduct ℝ ℂ ℂ) := ⟨RingHom.ker φ1.toRingHom, RingHom.ker_isPrime _⟩
  let P2 : PrimeSpectrum (TensorProduct ℝ ℂ ℂ) := ⟨RingHom.ker φ2.toRingHom, RingHom.ker_isPrime _⟩
  have hsub : ∀ Q R : PrimeSpectrum ℂ, Q = R := by
    intro Q R
    ext1
    rw [Ideal.eq_bot_of_prime Q.asIdeal, Ideal.eq_bot_of_prime R.asIdeal]
  have h : P1 = P2 := hinj (Prod.ext (hsub _ _) (hsub _ _))
  have hx : (1 : ℂ) ⊗ₜ[ℝ] Complex.I - Complex.I ⊗ₜ[ℝ] (1 : ℂ) ∈ P1.asIdeal := by
    show _ ∈ RingHom.ker φ1.toRingHom
    rw [RingHom.mem_ker]
    simp [φ1]
  rw [h] at hx
  have h2 : φ2.toRingHom ((1 : ℂ) ⊗ₜ[ℝ] Complex.I - Complex.I ⊗ₜ[ℝ] (1 : ℂ)) = 0 := hx
  simp [φ2] at h2
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h2
  simp at h3
