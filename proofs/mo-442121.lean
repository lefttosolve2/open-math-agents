import OMAStatements.S_mo_442121
import Mathlib

open Polynomial in
theorem OMA.roots_finite (K : Type*) [Field K] (A : Type*) [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsReduced A] (p : K[X]) (hp : p ≠ 0) :
    {a : A | aeval a p = 0}.Finite := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  -- the map to the product of residue fields
  let ψ : A → (∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) :=
    fun a m => Ideal.Quotient.mk m.asIdeal a
  have hψ : Function.Injective ψ := by
    intro a b hab
    apply (IsArtinianRing.equivPi A).injective
    funext m
    rw [IsArtinianRing.equivPi_apply, IsArtinianRing.equivPi_apply]
    exact congrFun hab m
  have hfin : (Set.univ.pi fun m : MaximalSpectrum A =>
      (p.rootSet (A ⧸ m.asIdeal))).Finite :=
    Set.Finite.pi fun m => p.rootSet_finite _
  refine (hfin.preimage hψ.injOn).subset ?_
  intro a ha
  change aeval a p = 0 at ha
  simp only [Set.mem_preimage, Set.mem_univ_pi]
  intro m
  rw [mem_rootSet]
  refine ⟨hp, ?_⟩
  have := aeval_algHom_apply (Ideal.Quotient.mkₐ K m.asIdeal) a p
  rw [ha, map_zero] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_442121.main := by
  intro K _ A _ _ _ _
  let b := Module.finBasis K A
  have hfin : ∀ i, Finite {a : A // Polynomial.aeval a (minpoly K (b i)) = 0} := fun i =>
    (OMA.roots_finite K A (minpoly K (b i))
      (minpoly.ne_zero (IsIntegral.of_finite K _))).to_subtype
  let f : (A ≃ₐ[K] A) → (∀ i, {a : A // Polynomial.aeval a (minpoly K (b i)) = 0}) :=
    fun σ i => ⟨σ (b i), by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  refine Finite.of_injective f ?_
  intro σ τ h
  have h1 : σ.toLinearMap = τ.toLinearMap := by
    apply b.ext
    intro i
    have := congrArg Subtype.val (congrFun h i)
    exact this
  ext x
  exact congrArg (fun g : A →ₗ[K] A => g x) h1
