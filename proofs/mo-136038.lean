import OMAStatements.S_mo_136038
open OMA.S_mo_136038
open AlgebraicGeometry CategoryTheory
namespace OMAAux_S_mo_136038
open AlgebraicGeometry CategoryTheory Polynomial
theorem main_aux : ¬ (∀ (X Y : Scheme.{0}) [IsNoetherian X] [IsNoetherian Y] [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [Flat f], (∀ y, f.finrank y = 2) →
    ∃ σ : X ⟶ X, σ ≫ f = f ∧ σ ≫ σ = 𝟙 X ∧
      X.fromSpecStalk (genericPoint X) ≫ σ ≠ X.fromSpecStalk (genericPoint X)) := by
  intro H
  let k := RatFunc (ZMod 2)
  let t : k := RatFunc.X
  let q : k[X] := X^2 - C t
  have hmonic : q.Monic := monic_X_pow_sub_C t two_ne_zero
  have hdeg : q.natDegree = 2 := natDegree_X_pow_sub_C
  have hns : ∀ r : k, r^2 ≠ t := by
    intro r h
    have hr : r ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at h
      exact RatFunc.X_ne_zero h.symm
    have := congrArg RatFunc.intDegree h
    rw [pow_two, RatFunc.intDegree_mul hr hr] at this
    simp only [t, RatFunc.intDegree_X] at this
    omega
  have hirr : Irreducible q := X_pow_sub_C_irreducible_of_prime Nat.prime_two hns
  have : Fact (Irreducible q) := ⟨hirr⟩
  let L := AdjoinRoot q
  have : Module.Finite k L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hrank : Module.finrank k L = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have two : (2 : L) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    have := congrArg ((algebraMap k L).comp (algebraMap (ZMod 2) k)) h2
    rwa [map_ofNat, map_zero] at this
  let f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsFinite f := by
    refine (IsFinite.SpecMap_iff _).mpr ?_
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Flat f := by
    refine Flat.SpecMap_iff.mpr ?_
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hfr : ∀ y, f.finrank y = 2 := by
    intro y
    show Scheme.Hom.finrank (Spec.map (CommRingCat.ofHom (algebraMap k L))) y = 2
    refine (Scheme.Hom.finrank_SpecMap_algebraMap k L y).trans ?_
    rw [Module.rankAtStalk_eq_finrank_of_free]
    exact hrank
  obtain ⟨σ, h1, _, h3⟩ := H (Spec (CommRingCat.of L)) (Spec (CommRingCat.of k)) f hfr
  apply h3
  have : σ = 𝟙 _ := by
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective σ
    subst hψ
    have hc : CommRingCat.ofHom (algebraMap k L) ≫ ψ = CommRingCat.ofHom (algebraMap k L) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      exact h1
    have hk : ∀ a : k, ψ.hom (algebraMap k L a) = algebraMap k L a := by
      intro a
      exact ConcreteCategory.congr_hom hc a
    let g : L →ₐ[k] L := { ψ.hom with commutes' := hk }
    have hroot : (AdjoinRoot.root q)^2 = algebraMap k L t := by
      have := AdjoinRoot.eval₂_root q
      simp only [q, eval₂_sub, eval₂_X_pow, eval₂_C] at this
      exact sub_eq_zero.mp this
    have hg : g = AlgHom.id k L := by
      apply AdjoinRoot.algHom_ext
      show g (AdjoinRoot.root q) = AdjoinRoot.root q
      have a : (g (AdjoinRoot.root q))^2 = (AdjoinRoot.root q)^2 := by
        rw [← map_pow, hroot, g.commutes]
      have b : (g (AdjoinRoot.root q) - AdjoinRoot.root q)^2 = 0 := by
        linear_combination a + (AdjoinRoot.root q ^ 2 - g (AdjoinRoot.root q) * AdjoinRoot.root q) * two
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp b)
    have : ψ = 𝟙 _ := by
      apply ConcreteCategory.hom_ext
      intro x
      exact AlgHom.congr_fun hg x
    rw [this, Spec.map_id]
  rw [this, Category.comp_id]
end OMAAux_S_mo_136038

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := by exact @OMAAux_S_mo_136038.main_aux
