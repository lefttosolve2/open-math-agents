import OMAStatements.S_mo_123348
open OMA.S_mo_123348
namespace OMAAux_S_mo_123348
open Polynomial TensorProduct
theorem main_aux : ¬ (∀ (k : Type) [Field k] [IsAlgClosed k]
    (R : Type) [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    (I : Ideal R) [I.IsPrime]
    (A B C : Type)
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module (R ⧸ I) C] [IsScalarTower R (R ⧸ I) C]
    [Module.Finite (R ⧸ I) C] [Module.Projective (R ⧸ I) C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C),
    Function.Injective f → Function.Exact f g → Function.Surjective g →
    Function.Injective (f.rTensor (R ⧸ I))) := by
  intro h
  let k := AlgebraicClosure ℚ
  let R := Polynomial k
  let I : Ideal R := Ideal.span {(X : R)}
  haveI hI : I.IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  let f : R →ₗ[R] R := LinearMap.mulLeft R (X : R)
  let g : R →ₗ[R] (R ⧸ I) := Submodule.mkQ I
  have hf : Function.Injective f := by
    intro a b hab
    exact mul_left_cancel₀ (X_ne_zero) hab
  have hex : Function.Exact f g := by
    intro y
    change Ideal.Quotient.mk I y = 0 ↔ y ∈ Set.range f
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
  have hg : Function.Surjective g := Submodule.mkQ_surjective I
  have hinj := h k R I R R (R ⧸ I) f g hf hex hg
  have h1 : (f.rTensor (R ⧸ I)) ((1:R) ⊗ₜ[R] (1 : R ⧸ I)) = 0 := by
    rw [LinearMap.rTensor_tmul]
    have e : f 1 = (X : R) • (1:R) := by simp [f]
    rw [e, TensorProduct.smul_tmul]
    have e2 : (X : R) • (1 : R ⧸ I) = 0 := by
      change Ideal.Quotient.mk I ((X:R) * 1) = 0
      rw [mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [e2, TensorProduct.tmul_zero]
  have h2 := hinj (h1.trans (map_zero _).symm)
  have h3 := congrArg (TensorProduct.lid R (R ⧸ I)) h2
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at h3
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI.ne_top
  exact one_ne_zero h3
end OMAAux_S_mo_123348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by exact @OMAAux_S_mo_123348.main_aux
