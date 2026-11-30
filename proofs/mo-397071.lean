import OMAStatements.S_mo_397071
import Mathlib

/-!
Proof of mo-397071. A derivation is determined by its values on finitely many algebra
generators of `R` over `S`, so evaluation at the generators embeds `Derivation S R M`
A-linearly into a finite power of `M`. The module `M` is finite over the Noetherian local ring
`A` and killed by `m ^ (e + 1)`; it is a finite module over the Artinian ring `A ⧸ m ^ (e + 1)`,
hence Noetherian and Artinian over `A`, and so is a finite power of it and every submodule.
Credit: @yhay81
-/

open IsLocalRing

private theorem fin_len_of_killed (A M : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (e : ℕ)
    (h : ∀ r ∈ (maximalIdeal A) ^ (e + 1), ∀ m : M, r • m = 0) : IsFiniteLength A M := by
  set I : Ideal A := (maximalIdeal A) ^ (e + 1) with hI
  have hmin : maximalIdeal A ∈ I.minimalPrimes := by
    refine ⟨⟨(maximalIdeal.isMaximal A).isPrime, Ideal.pow_le_self (by omega)⟩, ?_⟩
    intro q hq _
    exact hq.1.le_of_pow_le hq.2
  have hArt : IsArtinianRing (A ⧸ I) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hmin
  have hT : Module.IsTorsionBySet A M I := by
    intro m r
    exact h r.1 r.2 m
  letI : Module (A ⧸ I) M := hT.module
  have : IsScalarTower A (A ⧸ I) M := hT.isScalarTower
  have : Module.Finite (A ⧸ I) M := Module.Finite.of_restrictScalars_finite A (A ⧸ I) M
  have hA : IsArtinian (A ⧸ I) M := inferInstance
  have : IsArtinian A M :=
    isArtinian_of_surjective_algebraMap (R := A ⧸ I) Ideal.Quotient.mk_surjective
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨inferInstance, this⟩

theorem OMA.solution : type_of% @OMA.S_mo_397071.main := by
  intro S A R M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnil
  obtain ⟨e, he⟩ := hnil
  have he' : ∀ r ∈ (maximalIdeal A) ^ (e + 1), ∀ m : M, r • m = 0 :=
    fun r hr m => he r (Ideal.pow_le_pow_right (by omega) hr) m
  have hM := fin_len_of_killed A M e he'
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra S R).FG)
  let φ : Derivation S R M →ₗ[A] (s → M) :=
    { toFun := fun D x => D x.1
      map_add' := fun D₁ D₂ => by ext x; simp
      map_smul' := fun a D => by ext x; simp }
  have hφ : Function.Injective φ := by
    intro D₁ D₂ hD
    apply Derivation.ext_of_adjoin_eq_top (s : Set R) hs
    intro x hx
    exact congrFun hD ⟨x, hx⟩
  have hpi : IsFiniteLength A (s → M) := by
    rw [isFiniteLength_iff_isNoetherian_isArtinian] at hM ⊢
    obtain ⟨_, _⟩ := hM
    exact ⟨inferInstance, inferInstance⟩
  exact hpi.of_injective hφ
