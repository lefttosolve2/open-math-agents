import OMAStatements.S_mo_443589
import Mathlib

namespace OMA443589

open MvPolynomial

theorem gen {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {t : ℕ} (v : Fin t → M)
    (hsurj : Function.Surjective (Fintype.linearCombination R v)) (G : Set (Fin t → R))
    (hG : Submodule.span R G = LinearMap.ker (Fintype.linearCombination R v)) :
    RingHom.ker (MvPolynomial.aeval (R := R) (fun i => SymmetricAlgebra.ι R M (v i))).toRingHom =
      Ideal.span ((Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R))) '' G) := by
  set L := Fintype.linearCombination R v with hL
  set lin := Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R)) with hlin
  set J := Ideal.span (lin '' G) with hJ
  set φ := MvPolynomial.aeval (R := R) (fun i => SymmetricAlgebra.ι R M (v i)) with hφ
  have hcomp : ∀ g : Fin t → R, φ (lin g) = SymmetricAlgebra.ι R M (L g) := by
    intro g
    simp only [hlin, hL, Fintype.linearCombination_apply, map_sum, map_smul, hφ, aeval_X]
  have hGker : ∀ g ∈ G, L g = 0 := by
    intro g hg
    have : g ∈ LinearMap.ker L := hG ▸ Submodule.subset_span hg
    exact this
  apply le_antisymm
  · -- ker ≤ J
    let g0 : (Fin t → R) →ₗ[R] MvPolynomial (Fin t) R ⧸ J :=
      (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ lin
    have hle : LinearMap.ker L ≤ LinearMap.ker g0 := by
      rw [← hG, Submodule.span_le]
      intro g hg
      simp only [SetLike.mem_coe, LinearMap.mem_ker, g0, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨g, hg, rfl⟩
    let e := L.quotKerEquivOfSurjective hsurj
    let f : M →ₗ[R] MvPolynomial (Fin t) R ⧸ J :=
      (LinearMap.ker L).liftQ g0 hle ∘ₗ e.symm.toLinearMap
    have hf : ∀ x : Fin t → R, f (L x) = g0 x := by
      intro x
      have : e.symm (L x) = Submodule.Quotient.mk x := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
        Submodule.liftQ_apply]
    let ψ := SymmetricAlgebra.lift f
    have hψφ : ψ.comp φ = Ideal.Quotient.mkₐ R J := by
      apply MvPolynomial.algHom_ext
      intro i
      have hv : v i = L (Pi.single i 1) := by
        simp [hL, Fintype.linearCombination_apply, Pi.single_apply]
      simp only [AlgHom.coe_comp, Function.comp_apply, hφ, aeval_X, ψ]
      rw [SymmetricAlgebra.lift_ι_apply, hv, hf]
      simp [g0, hlin, Fintype.linearCombination_apply, Pi.single_apply]
    intro p hp
    have hp' : φ p = 0 := hp
    have : Ideal.Quotient.mkₐ R J p = 0 := by
      rw [← hψφ, AlgHom.comp_apply, hp', map_zero]
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  · rw [hJ, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    show φ (lin g) = 0
    rw [hcomp, hGker g hg, map_zero]

theorem solution_aux : ∀ (k : Type*) [Field k] (n t : ℕ) (B : Ideal (MvPolynomial (Fin n) k)),
    (∃ generators : Set (MvPolynomial (Fin n) k),
      B = Ideal.span generators ∧ ∀ p ∈ generators, p.support.card ≤ 2) →
    ∀ d : Fin t → (Fin n →₀ ℕ),
    let R := MvPolynomial (Fin n) k ⧸ B
    let m : Fin t → R := fun i => Ideal.Quotient.mk B (monomial (d i) (1 : k))
    let I := Ideal.span (Set.range m)
    let v := fun i => (⟨m i, Ideal.subset_span (Set.mem_range_self i)⟩ : I)
    ∀ G : Set (Fin t → R),
      Submodule.span R G = LinearMap.ker (Fintype.linearCombination R v) →
      let φ := MvPolynomial.aeval (fun i => SymmetricAlgebra.ι R I (v i))
      RingHom.ker φ.toRingHom =
        Ideal.span ((Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R))) '' G) := by
  intro k _ n t B _ d R m I v G hG φ
  apply gen v _ G hG
  rintro ⟨x, hx⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
  refine ⟨c, ?_⟩
  apply Subtype.ext
  simp only [Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, v]
  exact hc

end OMA443589

theorem OMA.solution : type_of% @OMA.S_mo_443589.main := OMA443589.solution_aux
