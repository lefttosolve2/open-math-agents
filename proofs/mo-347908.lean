import OMAStatements.S_mo_347908

namespace OMA.P_mo_347908

open OMA.S_mo_347908
open Polynomial
open scoped BigOperators

private lemma algEquiv_aeval_mv {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (σ : L ≃ₐ[K] L) (v : Fin n → L) (g : MvPolynomial (Fin n) K) :
    σ (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => σ (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

theorem solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hperm
  set y : L := MvPolynomial.aeval α g
  set S : Finset L := Finset.univ.image fun σ : L ≃ₐ[K] L =>
    MvPolynomial.aeval (fun i => α (perm σ i)) g
  have hS_eq : S = Finset.univ.image (fun σ : L ≃ₐ[K] L => σ y) := by
    ext z
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨σ, ?_⟩
      change σ (MvPolynomial.aeval α g) = MvPolynomial.aeval (fun i => α (perm σ i)) g
      rw [algEquiv_aeval_mv]
      exact congrArg (fun v => MvPolynomial.aeval v g) (funext fun i => hperm σ i)
    · rintro ⟨σ, rfl⟩
      refine ⟨σ, ?_⟩
      change MvPolynomial.aeval (fun i => α (perm σ i)) g = σ (MvPolynomial.aeval α g)
      rw [algEquiv_aeval_mv]
      exact congrArg (fun v => MvPolynomial.aeval v g) (funext fun i => (hperm σ i).symm)
  have hmin : (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (X - C z) := by
    have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    have hsep : (minpoly K y).Separable := Algebra.IsSeparable.isSeparable K y
    have hsep_L : ((minpoly K y).map (algebraMap K L)).Separable := hsep.map
    have hsplit : ((minpoly K y).map (algebraMap K L)).Splits :=
      Normal.splits (inferInstance : Normal K L) y
    have hmonic : ((minpoly K y).map (algebraMap K L)).Monic :=
      (minpoly.monic hint).map (algebraMap K L)
    have hnodup : ((minpoly K y).map (algebraMap K L)).roots.Nodup :=
      Polynomial.nodup_roots hsep_L
    have hroots_eq : ((minpoly K y).map (algebraMap K L)).roots.toFinset = S := by
      ext z
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map, ← Polynomial.aeval_def, hS_eq]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hz
        let pbY := IntermediateField.adjoin.powerBasis hint
        have hgenY : pbY.gen = ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩ := rfl
        have hmin_pbY : minpoly K pbY.gen = minpoly K y := by
          symm
          apply minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint)
          · apply Subtype.ext
            change (IntermediateField.val _) (Polynomial.aeval pbY.gen (minpoly K y)) = 0
            rw [← Polynomial.aeval_algHom_apply]
            exact minpoly.aeval K y
          · exact minpoly.monic hint
        let φ : IntermediateField.adjoin K ({y} : Set L) →ₐ[K] L :=
          pbY.lift z (by rw [hmin_pbY]; exact hz)
        have hφy : φ ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩ = z := by
          simpa [hgenY] using pbY.lift_gen z (by rw [hmin_pbY]; exact hz)
        let ψ : L →ₐ[K] L := AlgHom.liftNormal φ L
        have hψ_bij : Function.Bijective ψ :=
          ⟨ψ.injective, LinearMap.injective_iff_surjective.mp (show Function.Injective ψ.toLinearMap from ψ.injective)⟩
        let σ : L ≃ₐ[K] L := AlgEquiv.ofBijective ψ hψ_bij
        refine ⟨σ, ?_⟩
        have hlift := AlgHom.liftNormal_commutes φ L ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
        change ψ y = z
        simpa [hφy] using hlift
      · rintro ⟨σ, rfl⟩
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hprod := hsplit.eq_prod_roots_of_monic hmonic
    rw [hprod, ← hroots_eq]
    change (((minpoly K y).map (algebraMap K L)).roots.map (fun a => X - C a)).prod =
      ((((minpoly K y).map (algebraMap K L)).roots.toFinset.val).map (fun a => X - C a)).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  refine ⟨hmin, fun P hP => ?_⟩
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [hP, hmin]

end OMA.P_mo_347908

theorem OMA.solution : type_of% @OMA.S_mo_347908.main :=
  OMA.P_mo_347908.solution
