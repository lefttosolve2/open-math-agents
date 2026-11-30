import OMAStatements.S_mo_410290

open AlgebraicGeometry Algebra.TensorProduct CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_410290.main := by
  intro B A _ _ _ _ _ _ _ _ _ _
  let D := A ⊗[B] A
  let l : A →+* D := includeLeftRingHom
  let r : A →+* D := (includeRight (R := B)).toRingHom
  have e : l.comp (algebraMap B A) = r.comp (algebraMap B A) :=
    includeLeftRingHom_comp_algebraMap
  constructor
  · intro hinj a
    let _ : Algebra.FiniteType B A := .of_restrictScalars_finiteType ℂ B A
    let _ : Algebra.FiniteType ℂ D := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    let _ : IsJacobsonRing D := isJacobsonRing_of_finiteType (A := ℂ)
    change IsNilpotent (l a - r a)
    rw [← mem_nilradical, nilradical, Ideal.radical_eq_jacobson]
    apply Submodule.mem_sInf.mpr
    intro P₀ hP
    let P : Ideal D := P₀
    have hMax : P.IsMaximal := hP.2
    let _ : Field (D ⧸ P) := Ideal.Quotient.field P
    let _ : Module.Finite ℂ (D ⧸ P) := finite_of_finite_type_of_isJacobsonRing ℂ _
    let L := (Ideal.Quotient.mk P).comp l
    let R := (Ideal.Quotient.mk P).comp r
    let p : PrimeSpectrum D := ⟨P, hMax.isPrime⟩
    have hp : PrimeSpectrum.comap l p = PrimeSpectrum.comap r p := by
      apply hinj
      rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, e]
    have hscalar (c : ℂ) : l (algebraMap ℂ A c) = r (algebraMap ℂ A c) := by
      rw [IsScalarTower.algebraMap_apply ℂ B A]
      exact DFunLike.congr_fun e _
    obtain ⟨c, hc⟩ :=  (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2 (L a)
    have hcL : L (algebraMap ℂ A c) = L a := hc
    have hmem : a - algebraMap ℂ A c ∈ (PrimeSpectrum.comap l p).asIdeal := by
      change l (a - algebraMap ℂ A c) ∈ P
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change L (a - algebraMap ℂ A c) = 0
      rw [map_sub, hcL, sub_self]
    rw [hp] at hmem
    change r (a - algebraMap ℂ A c) ∈ P at hmem
    have hcR : R a = R (algebraMap ℂ A c) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    exact hcL.symm.trans ((congrArg (Ideal.Quotient.mk P) (hscalar c)).trans hcR.symm)
  · intro hn x y hxy
    let f := Spec.map (CommRingCat.ofHom (algebraMap B A))
    obtain ⟨z, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := f) x y hxy
    obtain ⟨p, rfl⟩ := (Scheme.homeoOfIso (pullbackSpecIso B A A).symm).surjective z
    change pullback.fst f f ((pullbackSpecIso B A A).inv p) = x at hx
    change pullback.snd f f ((pullbackSpecIso B A A).inv p) = y at hy
    rw [← Scheme.Hom.comp_apply, pullbackSpecIso_inv_fst, Spec.map_apply] at hx
    rw [← Scheme.Hom.comp_apply, pullbackSpecIso_inv_snd, Spec.map_apply] at hy
    rw [← hx, ← hy]
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    change l a ∈ p.asIdeal ↔ r a ∈ p.asIdeal
    have hnil : IsNilpotent (l a - r a) := hn a
    have hmem : l a - r a ∈ p.asIdeal := by
      apply Ideal.IsPrime.isRadical p.isPrime
      obtain ⟨n, hpow⟩ := hnil
      exact Ideal.mem_radical_iff.mpr ⟨n, hpow.symm ▸ p.asIdeal.zero_mem⟩
    constructor
    · intro ha
      simpa using p.asIdeal.sub_mem ha hmem
    · intro ha
      simpa using p.asIdeal.add_mem hmem ha
