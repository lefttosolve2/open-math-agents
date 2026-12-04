import OMAStatements.S_mo_21751
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Complex.Basic

namespace OMA.P_mo_21751

open TensorProduct

theorem solution :
    ¬ Function.Injective (fun p : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) =>
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom
          p)) := by
  intro hinj
  -- Two surjective ℝ-algebra homs φ₁, φ₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ
  let φ₁ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all _ _)
  let φ₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom (fun _ _ => Commute.all _ _)
  have h1_prime : (RingHom.ker φ₁.toRingHom).IsPrime :=
    RingHom.ker_isPrime φ₁.toRingHom
  have h2_prime : (RingHom.ker φ₂.toRingHom).IsPrime :=
    RingHom.ker_isPrime φ₂.toRingHom
  let p₁ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₁.toRingHom, h1_prime⟩
  let p₂ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₂.toRingHom, h2_prime⟩
  -- Both map to the unique point (⊥, ⊥) in PrimeSpectrum ℂ × PrimeSpectrum ℂ!
  have heq_img :
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p₁,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p₁) =
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p₂,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p₂) := by
    have hsub : ∀ q₁ q₂ : PrimeSpectrum ℂ, q₁ = q₂ := fun q₁ q₂ => by
      apply PrimeSpectrum.ext
      rw [Ideal.eq_bot_of_prime q₁.asIdeal, Ideal.eq_bot_of_prime q₂.asIdeal]
    exact Prod.ext (hsub _ _) (hsub _ _)
  have hp_eq : p₁ = p₂ := hinj heq_img
  -- Yet Complex.I ⊗ₜ 1 - 1 ⊗ₜ Complex.I lies in ker φ₁ \ ker φ₂!
  let z : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I
  have hz1 : z ∈ p₁.asIdeal := by
    show φ₁ z = 0
    simp [z, φ₁]
  have hz2 : z ∉ p₂.asIdeal := by
    show φ₂ z ≠ 0
    simp only [z, φ₂, map_sub, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      AlgHom.coe_coe, map_one, mul_one, one_mul]
    change Complex.I - Complex.conjAe Complex.I ≠ 0
    have hconj : Complex.conjAe Complex.I = -Complex.I := Complex.conj_I
    rw [hconj, sub_neg_eq_add]
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  rw [hp_eq] at hz1
  exact hz2 hz1

end OMA.P_mo_21751

theorem OMA.solution : type_of% @OMA.S_mo_21751.main :=
  OMA.P_mo_21751.solution
