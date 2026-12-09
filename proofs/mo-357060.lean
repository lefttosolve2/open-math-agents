import OMAStatements.S_mo_357060
import Mathlib

-- Problem: mo-357060
-- Upstream: https://mathoverflow.net/questions/357060
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux357060

open AlgebraicGeometry CategoryTheory TensorProduct

lemma alg (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A] (e : R)
    (he : algebraMap R A e = 0) (hee : e * e = 0)
    (hann : ∀ r, e * r = 0 → ∃ s, r = e * s) : (1 : A) = 0 := by
  let f : R →ₗ[R] R := LinearMap.lsmul R R e
  have hf : ∀ r, f r = e * r := fun r => rfl
  have hex : Function.Exact f f := by
    intro y
    constructor
    · intro h
      obtain ⟨s, hs⟩ := hann y h
      exact ⟨s, hs.symm⟩
    · rintro ⟨s, rfl⟩
      rw [hf, hf, ← mul_assoc, hee, zero_mul]
  have hex2 := Module.Flat.lTensor_exact A hex
  have hsm : ∀ a : A, e • a = 0 := by
    intro a
    rw [Algebra.smul_def, he, zero_mul]
  have hzero : f.lTensor A = 0 := by
    apply TensorProduct.ext'
    intro a r
    rw [LinearMap.lTensor_tmul, hf, LinearMap.zero_apply]
    have : e * r = e • r := rfl
    rw [this, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hsm, TensorProduct.zero_tmul]
  have h1 : (f.lTensor A) ((1 : A) ⊗ₜ[R] (1 : R)) = 0 := by rw [hzero]; rfl
  obtain ⟨y, hy⟩ := (hex2 _).1 h1
  rw [hzero] at hy
  have h2 := congrArg (TensorProduct.rid R A) hy
  simp at h2
  exact h2.symm

lemma dual_ann (k : Type) [Field k] (r : DualNumber k)
    (h : (DualNumber.eps : DualNumber k) * r = 0) :
    ∃ s, r = DualNumber.eps * s := by
  have h1 : r.fst = 0 := by
    have := congrArg TrivSqZeroExt.snd h
    simpa using this
  refine ⟨TrivSqZeroExt.inl r.snd, ?_⟩
  ext <;> simp [h1]

lemma prime_iff (k : Type) [Field k] (p : Ideal (DualNumber k)) [hp : p.IsPrime]
    (a : DualNumber k) : a ∈ p ↔ a.fst = 0 := by
  constructor
  · intro ha
    by_contra hne
    have hu : IsUnit a := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 hne)
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
  · intro ha
    have h2 : a * a = 0 := by
      ext <;> simp [ha]
    have : a * a ∈ p := by rw [h2]; exact zero_mem _
    exact (hp.mem_or_mem this).elim id id

end OMA.Aux357060

open OMA.Aux357060 AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_357060.main := by
  intro k _
  let ψ : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  refine ⟨Spec.map ψ, ⟨?_⟩, ?_⟩
  · intro z
    obtain ⟨x0⟩ : Nonempty (Spec (CommRingCat.of k)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum k))
    refine ⟨x0, ?_⟩
    change PrimeSpectrum.comap ψ.hom x0 = z
    apply PrimeSpectrum.ext
    ext a
    have hz : (z : PrimeSpectrum (DualNumber k)).asIdeal.IsPrime := PrimeSpectrum.isPrime z
    have hx := (PrimeSpectrum.comap ψ.hom x0).isPrime
    rw [prime_iff k _ a, prime_iff k _ a]
  · intro ι X g hflat hsurj
    obtain ⟨z0⟩ : Nonempty (Spec (CommRingCat.of (DualNumber k))) :=
      inferInstanceAs (Nonempty (PrimeSpectrum (DualNumber k)))
    obtain ⟨i, x, -⟩ := hsurj z0
    let 𝒰 := (X i).affineOpenCover
    obtain ⟨y, -⟩ := 𝒰.covers x
    have hι : IsOpenImmersion (𝒰.f (𝒰.idx x)) := 𝒰.map_prop _
    have := hflat i
    have hfl : Flat (𝒰.f (𝒰.idx x) ≫ g i ≫ Spec.map ψ) := inferInstance
    rw [← Category.assoc, ← Spec.map_preimage (𝒰.f (𝒰.idx x) ≫ g i), ← Spec.map_comp,
      Flat.SpecMap_iff] at hfl
    set φ := Spec.preimage (𝒰.f (𝒰.idx x) ≫ g i) with hφ
    have hfl2 : (φ.hom.comp ψ.hom).Flat := hfl
    let _ : Algebra (DualNumber k) (𝒰.X (𝒰.idx x)) := (φ.hom.comp ψ.hom).toAlgebra
    have hfl3 : Module.Flat (DualNumber k) (𝒰.X (𝒰.idx x)) := hfl2
    have h10 := alg (DualNumber k) (𝒰.X (𝒰.idx x)) DualNumber.eps
      (by
        change φ.hom (ψ.hom DualNumber.eps) = 0
        have : ψ.hom (DualNumber.eps : DualNumber k) = 0 := by
          change TrivSqZeroExt.fst (DualNumber.eps : DualNumber k) = 0
          simp
        rw [this, map_zero])
      (by simp) (dual_ann k)
    have hy : (y : PrimeSpectrum (𝒰.X (𝒰.idx x))).asIdeal.IsPrime := PrimeSpectrum.isPrime y
    exact hy.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [h10]; exact zero_mem _))
