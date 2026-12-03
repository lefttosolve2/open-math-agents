import OMAStatements.S_mo_123348
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := fun h => by
  have hprime : (Ideal.span {(Polynomial.X : Polynomial ℂ)}).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hf : Function.Injective
      (LinearMap.mulLeft (Polynomial ℂ) (Polynomial.X : Polynomial ℂ)) := by
    intro a b hab
    exact mul_left_cancel₀ Polynomial.X_ne_zero hab
  have hg : Function.Surjective ((Ideal.Quotient.mkₐ (Polynomial ℂ)
      (Ideal.span {(Polynomial.X : Polynomial ℂ)})).toLinearMap) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, rfl⟩
  have hex : Function.Exact (LinearMap.mulLeft (Polynomial ℂ) (Polynomial.X : Polynomial ℂ))
      ((Ideal.Quotient.mkₐ (Polynomial ℂ)
        (Ideal.span {(Polynomial.X : Polynomial ℂ)})).toLinearMap) := by
    intro y
    show Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ)}) y = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have hinj := h ℂ (Polynomial ℂ) (Ideal.span {(Polynomial.X : Polynomial ℂ)}) (Polynomial ℂ)
    (Polynomial ℂ) (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)})
    (LinearMap.mulLeft (Polynomial ℂ) (Polynomial.X : Polynomial ℂ))
    ((Ideal.Quotient.mkₐ (Polynomial ℂ)
      (Ideal.span {(Polynomial.X : Polynomial ℂ)})).toLinearMap) hf hex hg
  have e2 : (Polynomial.X : Polynomial ℂ)
      • (1 : Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}) = 0 := by
    show (Submodule.Quotient.mk ((Polynomial.X : Polynomial ℂ) • (1 : Polynomial ℂ))
      : Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}) = 0
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
    exact Ideal.mem_span_singleton_self _
  have h0 : (LinearMap.mulLeft (Polynomial ℂ) (Polynomial.X : Polynomial ℂ)).rTensor
      (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)})
      ((1 : Polynomial ℂ) ⊗ₜ[Polynomial ℂ]
        (1 : Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)})) = 0 := by
    rw [LinearMap.rTensor_tmul]
    have e : (LinearMap.mulLeft (Polynomial ℂ) (Polynomial.X : Polynomial ℂ)) 1
        = (Polynomial.X : Polynomial ℂ) • (1 : Polynomial ℂ) := by
      rw [LinearMap.mulLeft_apply, smul_eq_mul]
    rw [e, TensorProduct.smul_tmul]
    exact (congrArg (fun t => (1 : Polynomial ℂ) ⊗ₜ[Polynomial ℂ] t) e2).trans
      (TensorProduct.tmul_zero _ _)
  have h1 : ((1 : Polynomial ℂ) ⊗ₜ[Polynomial ℂ]
      (1 : Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)})) = 0 :=
    hinj (h0.trans (map_zero _).symm)
  have h2 := congrArg (TensorProduct.lid (Polynomial ℂ)
    (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)})) h1
  rw [TensorProduct.lid_tmul, map_zero, one_smul] at h2
  exact one_ne_zero h2
