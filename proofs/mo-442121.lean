import OMAStatements.S_mo_442121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442121.main := by
  classical
  intro K _ A _ _ _ _
  have : IsNoetherian K A := inferInstance
  have : IsNoetherianRing A := ⟨fun I => by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.restrictScalars K)
    refine ⟨s, le_antisymm ?_ ?_⟩
    · refine Submodule.span_le.mpr fun x hx => ?_
      change x ∈ I.restrictScalars K
      rw [← hs]
      exact Submodule.subset_span hx
    · intro x hx
      have hx' : x ∈ Submodule.span K (s : Set A) := by
        change x ∈ I.restrictScalars K at hx
        rwa [← hs] at hx
      exact (Submodule.span_le.mpr Submodule.subset_span :
        Submodule.span K (s : Set A) ≤ (Submodule.span A (s : Set A)).restrictScalars K) hx'⟩
  have hfin_mp : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have hinf_mp : sInf (minimalPrimes A) = (⊥ : Ideal A) := by
    rw [Ideal.sInf_minimalPrimes]
    exact Ideal.isRadical_bot.radical
  have h_roots_fin : ∀ (P : Polynomial K), P ≠ 0 →
      Finite { a : A // Polynomial.aeval a P = 0 } := by
    intro P hP
    have : Finite (minimalPrimes A) := hfin_mp.to_subtype
    have h_each : ∀ p : minimalPrimes A,
        Finite { x : A ⧸ p.1 // Polynomial.aeval x P = 0 } := by
      intro p
      have : p.1.IsPrime := p.2.1.1
      let P' : Polynomial (A ⧸ p.1) := P.map (algebraMap K (A ⧸ p.1))
      have hP' : P' ≠ 0 := Polynomial.map_ne_zero hP
      have hsub : ∀ x : A ⧸ p.1, Polynomial.aeval x P = 0 → x ∈ P'.roots := by
        intro x hx
        rw [Polynomial.mem_roots hP', Polynomial.IsRoot, Polynomial.eval_map]
        simpa [Polynomial.aeval_def] using hx
      refine Finite.of_injective
        (fun x : { x : A ⧸ p.1 // Polynomial.aeval x P = 0 } =>
          (⟨x.1, Multiset.mem_toFinset.mpr (hsub x.1 x.2)⟩ : P'.roots.toFinset)) ?_
      intro x y hxy
      exact Subtype.ext (by simpa using hxy)
    refine Finite.of_injective
      (fun a : { a : A // Polynomial.aeval a P = 0 } =>
        (fun p : minimalPrimes A =>
          ⟨Ideal.Quotient.mk p.1 a.1, by
            change Polynomial.aeval (Ideal.Quotient.mkₐ K p.1 a.1) P = 0
            rw [Polynomial.aeval_algHom_apply, a.2, map_zero]⟩ :
          ∀ p : minimalPrimes A, { x : A ⧸ p.1 // Polynomial.aeval x P = 0 })) ?_
    intro a b hab
    ext1
    rw [← sub_eq_zero]
    have hmem : a.1 - b.1 ∈ sInf (minimalPrimes A) := by
      rw [Ideal.mem_sInf]
      intro p hp
      have h := congrArg Subtype.val (congrFun hab ⟨p, hp⟩)
      exact Ideal.Quotient.eq.mp h
    rw [hinf_mp] at hmem
    exact Ideal.mem_bot.mp hmem
  let b := Module.Basis.ofVectorSpace K A
  have : Finite (Module.Basis.ofVectorSpaceIndex K A) := Module.Finite.finite_basis b
  have h_alg : ∀ i : Module.Basis.ofVectorSpaceIndex K A,
      minpoly K (b i) ≠ 0 := fun i => minpoly.ne_zero (Algebra.IsIntegral.isIntegral (b i))
  have : ∀ i, Finite { a : A // Polynomial.aeval a (minpoly K (b i)) = 0 } :=
    fun i => h_roots_fin (minpoly K (b i)) (h_alg i)
  refine Finite.of_injective
    (fun (σ : A ≃ₐ[K] A) (i : Module.Basis.ofVectorSpaceIndex K A) =>
      (⟨σ (b i), by
        change Polynomial.aeval (σ.toAlgHom (b i)) (minpoly K (b i)) = 0
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩ :
          { a : A // Polynomial.aeval a (minpoly K (b i)) = 0 })) ?_
  intro σ τ hστ
  ext x
  have h_eq : ∀ i, σ.toLinearMap (b i) = τ.toLinearMap (b i) := fun i =>
    congrArg Subtype.val (congrFun hστ i)
  exact LinearMap.congr_fun (b.ext h_eq) x
